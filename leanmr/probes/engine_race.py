#!/usr/bin/env python3
"""Race the per-file check engines on real TauCeti modules: `lake build`, Lean Beam, LeanMR's fork engine.

Run inside the worker's view (cwd = the checkout), one arm at a time:
  python -m leanmr.inview -- python3 leanmr/probes/engine_race.py --arm fork [--native] --out OUT.jsonl FILE...
  ... --arm beam --all-open FILE...   memory with every FILE open at once (beam documents or fork parents)

Appends one JSON record per check and per memory scope to OUT. Every edited file is restored after its scenario.
"""

from __future__ import annotations

import argparse
import json
import os
import pwd
import re
import select
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from dataclasses import asdict, dataclass, field
from pathlib import Path

LOGIN = Path(pwd.getpwuid(os.getuid()).pw_dir)
TOOLCHAIN = LOGIN / ".elan/toolchains/leanprover--lean4---v4.37.0-rc1"
NATIVE_LIB = "libmathlib_native.so"

# The lakefile's leanOptions, which a fork child must set itself. Elab.async is what `lean` and the language
# server switch on when it is unset; the REPL frontend leaves it off.
LAKE_OPTIONS = [
    "warningAsError true",
    "linter.mathlibStandardSet true",
    "linter.unusedVariables.analyzeTactics true",
    "linter.style.longFile 1500",
    "linter.style.longFileDefValue 1500",
    "linter.style.header true",
]
GOOD = "example : (2 : ℕ) + 2 = 4 := by norm_num"
BAD = "example : (2 : ℕ) + 2 = 5 := by norm_num"
TOP = "example : True := trivial"
SCENARIOS = ("cold", "unchanged", "good", "bad", "top")
IMPORT_LINE = re.compile(r"^(public\s+)?(meta\s+)?import\s")


def scenario_text(text: str, scenario: str) -> str:
    if scenario == "good":
        return f"{text}\n{GOOD}\n"
    if scenario == "bad":
        return f"{text}\n{BAD}\n"
    if scenario == "top":
        # Between the imports and the module doc, where lake reports the header linter's doc-string error.
        assert "\n/-!" in text
        return text.replace("\n/-!", f"\n{TOP}\n\n/-!", 1)
    return text


def split_header(text: str) -> tuple[str, str, int]:
    """Header = the text through the last import line before the module doc; returns (header, body, header lines)."""
    lines = text.splitlines(keepends=True)
    doc = next(i for i, line in enumerate(lines) if line.startswith("/-!"))
    last = max(i for i, line in enumerate(lines[:doc]) if IMPORT_LINE.match(line))
    return "".join(lines[: last + 1]), "".join(lines[last + 1 :]), last + 1


@dataclass
class Diag:
    severity: str
    line: int  # 1-based line in the checked file
    message: str  # first line only


@dataclass
class Check:
    arm: str
    native: bool
    file: str
    scenario: str
    seconds: float
    diags: list[Diag]
    parts: dict = field(default_factory=dict)
    kind: str = "check"


def emit(out: Path, record) -> None:
    data = asdict(record) if not isinstance(record, dict) else record
    with out.open("a") as fh:
        fh.write(json.dumps(data) + "\n")
    if data.get("kind") == "check":
        errs = [f"{d['line']}: {d['message'][:90]}" for d in data["diags"] if d["severity"] == "error"]
        print(
            f"{data['arm']:5s} native={data['native']!s:5s} {data['file']:55s} {data['scenario']:9s} "
            f"{data['seconds']:8.2f}s errors={len(errs)} {errs[:2]}",
            flush=True,
        )


def first_line(s: str) -> str:
    return next((line for line in str(s).splitlines() if line.strip()), "")


# ---------------------------------------------------------------------------------------------- process memory


def _read(path: str) -> str:
    try:
        with open(path) as fh:
            return fh.read()
    except OSError:
        return ""


def cpu_seconds(pid: int) -> float:
    fields = _read(f"/proc/{pid}/stat").rsplit(") ", 1)[-1].split()
    return (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK") if len(fields) > 12 else 0.0


def _kib(text: str, key: str) -> int:
    m = re.search(rf"^{key}:\s+(\d+) kB", text, re.M)
    return int(m.group(1)) if m else 0


@dataclass
class Proc:
    pid: int
    role: str
    cmd: str
    peak_rss_kib: int = 0  # VmHWM, exact
    max_pss_kib: int = 0  # sampled
    max_private_dirty_kib: int = 0  # sampled
    native: bool = False  # libmathlib_native.so mapped
    cpu_s: float = 0.0  # utime + stime at the last sample


class Sampler:
    """Samples every Lean process of the arm: toolchain binaries and the fork engine binaries."""

    def __init__(self, binaries: set[str], interval: float = 0.25):
        self.binaries = binaries
        self.interval = interval
        self.procs: dict[int, Proc] = {}
        self.max_total_rss_kib = 0
        self.max_total_pss_kib = 0
        self.lock = threading.Lock()
        self.stop_event = threading.Event()
        self.thread = threading.Thread(target=self._run, daemon=True)

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *exc):
        self.stop_event.set()
        self.thread.join()

    def reset(self) -> None:
        with self.lock:
            self.procs = {}
            self.max_total_rss_kib = self.max_total_pss_kib = 0

    def _role(self, pid: int, exe: str, argv: list[str]) -> str:
        name = Path(exe).name
        if name.startswith("fork_repl"):
            ppid = int(_read(f"/proc/{pid}/stat").rsplit(") ", 1)[-1].split()[1] or 0)
            return "fork-parent" if ppid == os.getpid() else "fork-child"
        if name == "lean":
            return "lean-worker" if "--worker" in argv else "lean-server" if "--server" in argv else "lean"
        return name

    def sample_once(self) -> None:
        total_rss = total_pss = 0
        for entry in os.scandir("/proc"):
            if not entry.name.isdigit():
                continue
            pid = int(entry.name)
            try:
                exe = os.readlink(f"/proc/{pid}/exe")
            except OSError:
                continue
            if exe not in self.binaries:
                continue
            status = _read(f"/proc/{pid}/status")
            rollup = _read(f"/proc/{pid}/smaps_rollup")
            if not status:
                continue
            argv = _read(f"/proc/{pid}/cmdline").split("\0")
            with self.lock:
                p = self.procs.get(pid)
                if p is None:
                    p = self.procs[pid] = Proc(pid, self._role(pid, exe, argv), " ".join(argv)[:160])
                p.peak_rss_kib = max(p.peak_rss_kib, _kib(status, "VmHWM"))
                p.max_pss_kib = max(p.max_pss_kib, _kib(rollup, "Pss"))
                p.max_private_dirty_kib = max(p.max_private_dirty_kib, _kib(rollup, "Private_Dirty"))
                if not p.native and NATIVE_LIB in _read(f"/proc/{pid}/maps"):
                    p.native = True
                p.cpu_s = max(p.cpu_s, cpu_seconds(pid))
            total_rss += _kib(status, "VmRSS")
            total_pss += _kib(rollup, "Pss")
        with self.lock:
            self.max_total_rss_kib = max(self.max_total_rss_kib, total_rss)
            self.max_total_pss_kib = max(self.max_total_pss_kib, total_pss)

    def _run(self) -> None:
        while not self.stop_event.is_set():
            self.sample_once()
            self.stop_event.wait(self.interval)

    def record(self, arm: str, native: bool, scope: str) -> dict:
        self.sample_once()
        with self.lock:
            procs = sorted(self.procs.values(), key=lambda p: p.pid)
            return {
                "kind": "memory",
                "arm": arm,
                "native": native,
                "scope": scope,
                "max_total_rss_mib": round(self.max_total_rss_kib / 1024),
                "max_total_pss_mib": round(self.max_total_pss_kib / 1024),
                "procs": [asdict(p) for p in procs],
            }


NATIVE_ELAN = LOGIN / ".cache/leanmr/race-native-elan"
BEAM_COMPONENTS = ("lean-beam", "beam-daemon", "lean-beam-mcp")


def native_toolchain(preload: str) -> Path:
    """A copy of the toolchain, laid out as an elan toolchain, whose bin/lean execs the real lean with LD_PRELOAD.

    Lake compiles with <`$LEAN --print-prefix`>/bin/lean. Beam runs the lean of the elan toolchain the project's
    lean-toolchain names (so ELAN_HOME points here) and insists on its own components being regular files inside
    that toolchain (so they are copies). Everything else is a symlink to the real toolchain.
    """
    out = NATIVE_ELAN / "toolchains" / TOOLCHAIN.name
    if (out / "bin/lean").exists():
        return out
    tmp = Path(tempfile.mkdtemp(dir=LOGIN / ".cache/leanmr", prefix="race-native-elan."))
    tc = tmp / "toolchains" / TOOLCHAIN.name
    (tc / "lib").mkdir(parents=True)
    (tc / "bin").mkdir()
    for path in TOOLCHAIN.iterdir():
        if path.name not in ("bin", "lib"):
            (tc / path.name).symlink_to(path)
    for path in (TOOLCHAIN / "lib").iterdir():
        if path.name == "lean-beam":
            shutil.copytree(path, tc / "lib" / path.name)
        else:
            (tc / "lib" / path.name).symlink_to(path)
    for path in (TOOLCHAIN / "bin").iterdir():
        if path.name in BEAM_COMPONENTS:
            shutil.copy2(path, tc / "bin" / path.name)
        elif path.name != "lean":
            (tc / "bin" / path.name).symlink_to(path)
    real = TOOLCHAIN / "bin/lean"
    (tc / "bin/lean").write_text(
        "#!/bin/sh\n"
        f'case "$1" in --print-prefix) echo {out}; exit 0;; '
        f'--githash|--version|-v|--print-libdir|--help|-h) exec {real} "$@";; esac\n'
        f'LD_PRELOAD={preload} exec {real} "$@"\n'
    )
    (tc / "bin/lean").chmod(0o755)
    NATIVE_ELAN.mkdir(parents=True, exist_ok=True)
    tmp.joinpath("toolchains").rename(NATIVE_ELAN / "toolchains")
    tmp.rmdir()
    return out


# ------------------------------------------------------------------------------------------------------ arms


class LakeArm:
    """`lake build <Module>`. Lake keys rebuilds on content hashes and the artifact cache, so every build that should
    compile gets a fresh trailing comment; the unchanged re-check builds the same bytes again."""

    name = "lake"
    DIAG = re.compile(r"^(error|warning|info): (.+?\.lean):(\d+):(\d+): (.*)$")

    def __init__(self, env: dict, native: bool):
        self.env = env
        self.native = native

    def build(self, rel: str) -> tuple[float, list[Diag], dict]:
        module = rel.removesuffix(".lean").replace("/", ".")
        t = time.monotonic()
        proc = subprocess.run(["lake", "build", module], env=self.env, capture_output=True, text=True)
        seconds = time.monotonic() - t
        diags = []
        for line in (proc.stdout + proc.stderr).splitlines():
            m = self.DIAG.match(line)
            if m and m.group(2) == rel:
                diags.append(Diag(m.group(1), int(m.group(3)), m.group(5)))
        tail = [
            line for line in proc.stdout.splitlines() if "Built" in line or "Replayed" in line or "Building" in line
        ][-1:]
        return seconds, diags, {"rc": proc.returncode, "lake": tail}

    def run_file(self, rel: str, text: str, out: Path) -> None:
        path = Path(rel)
        try:
            for scenario in SCENARIOS:
                if scenario != "unchanged":
                    path.write_text(f"{scenario_text(text, scenario)}\n-- engine-race {uuid.uuid4().hex}\n")
                seconds, diags, parts = self.build(rel)
                emit(out, Check(self.name, self.native, rel, scenario, seconds, diags, parts))
                if scenario != "cold":
                    path.write_text(text)
        finally:
            path.write_text(text)
        seconds, diags, parts = self.build(rel)  # leave .lake holding the original's outputs
        emit(out, Check(self.name, self.native, rel, "restore", seconds, diags, parts))


class BeamArm:
    """Lean Beam: one live session owner, `sync <file> +all-diagnostics` after each save."""

    name = "beam"
    DIAG = re.compile(r"^beam: diagnostic (\w+) \S+?:(\d+):\d+: (.*)$")

    def __init__(self, env: dict, native: bool, toolchain: Path):
        self.env = {**env, "ELAN_HOME": str(NATIVE_ELAN)} if native else env
        self.native = native
        self.beam = toolchain / "bin/lean-beam"
        self.root = Path.cwd()
        self.proc = None

    def base(self) -> list[str]:
        return [str(self.beam), "--root", str(self.root), "--session-dir", self.sessions]

    def start(self) -> float:
        self.sessions = tempfile.mkdtemp(prefix="race-beam-")
        self.log = open(Path(self.sessions).with_suffix(".log"), "w")
        t = time.monotonic()
        self.proc = subprocess.Popen(
            [*self.base(), "serve"], env=self.env, stdout=subprocess.PIPE, stderr=self.log, text=True
        )
        for line in self.proc.stdout:
            self.log.write(line)
            if '"state":"running"' in line.replace(" ", ""):
                break
        else:
            raise RuntimeError(f"beam serve exited before running, see {self.log.name}")
        seconds = time.monotonic() - t
        threading.Thread(target=lambda: [self.log.write(line) for line in self.proc.stdout], daemon=True).start()
        return seconds

    def sync(self, rel: str) -> tuple[float, list[Diag], dict]:
        t = time.monotonic()
        proc = subprocess.run(
            [*self.base(), "sync", rel, "+all-diagnostics"], env=self.env, capture_output=True, text=True
        )
        seconds = time.monotonic() - t
        reply = json.loads(proc.stdout.strip().splitlines()[-1])
        if not reply.get("ok"):
            raise RuntimeError(f"beam sync failed: {proc.stdout[-500:]} {proc.stderr[-500:]}")
        # The JSON reply carries only counts; +all-diagnostics prints each diagnostic on stderr.
        diags = [
            Diag(m.group(1), int(m.group(2)), m.group(3)) for m in map(self.DIAG.match, proc.stderr.splitlines()) if m
        ]
        counts = reply["result"]["diagnostics"]["counts"]
        if counts["total"] != len(diags):
            raise RuntimeError(f"beam reported {counts} but printed {len(diags)} diagnostics: {proc.stderr[-800:]}")
        return seconds, diags, {"version": reply["result"].get("version")}

    def stop(self) -> None:
        subprocess.run([*self.base(), "stop"], env=self.env, capture_output=True, text=True)
        try:
            self.proc.wait(timeout=60)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()

    def run_file(self, rel: str, text: str, out: Path) -> None:
        path = Path(rel)
        serve = self.start()
        try:
            seconds, diags, parts = self.sync(rel)
            emit(
                out,
                Check(
                    self.name,
                    self.native,
                    rel,
                    "cold",
                    serve + seconds,
                    diags,
                    {"serve": serve, "sync": seconds, **parts},
                ),
            )
            for scenario in SCENARIOS[1:]:
                if scenario != "unchanged":
                    path.write_text(scenario_text(text, scenario))
                seconds, diags, parts = self.sync(rel)
                emit(out, Check(self.name, self.native, rel, scenario, seconds, diags, parts))
                if scenario != "unchanged":
                    path.write_text(text)
                    seconds, diags, parts = self.sync(rel)
                    emit(out, Check(self.name, self.native, rel, "restore", seconds, diags, parts))
        finally:
            path.write_text(text)
            self.stop()

    def open_all(self, rels: list[str], out: Path) -> None:
        serve = self.start()
        try:
            for rel in rels:
                seconds, diags, parts = self.sync(rel)
                emit(out, Check(self.name, self.native, rel, "all-open", seconds, diags, {"serve": serve, **parts}))
        except BaseException:
            self.stop()
            raise
        time.sleep(2)


class ForkParent:
    """One warm ForkRepl parent per file context; every check runs in a fresh forked child."""

    def __init__(self, binary: Path, env: dict, header: str, log: Path):
        self.log = open(log, "w")
        t = time.monotonic()
        self.proc = subprocess.Popen(
            [str(binary)],
            env={**env, "LEANMR_HEADER": header},
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self.log,
            text=True,
            bufsize=1,
        )
        while True:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError(f"ForkRepl parent died, see {log}")
            if line.startswith("READY"):
                break
        self.ready_seconds = time.monotonic() - t
        self.banner = line.strip()

    def command(self, line: str) -> dict:
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        return json.loads(self.proc.stdout.readline())

    def check(self, commands: list[str]) -> tuple[float, list[dict], dict]:
        """Runs `commands` as REPL commands chained by env in one fresh child; returns the responses."""
        tmp = Path(tempfile.mkdtemp(prefix="race-fork-"))
        in_fifo, out_fifo = tmp / "in", tmp / "out"
        os.mkfifo(in_fifo)
        os.mkfifo(out_fifo)
        t = time.monotonic()
        out_fd = os.open(out_fifo, os.O_RDONLY | os.O_NONBLOCK)
        pid = self.command(f"OPEN {in_fifo} {out_fifo}")["pid"]
        in_fd = os.open(in_fifo, os.O_WRONLY)
        responses, buf, env = [], b"", 0
        for cmd in commands:
            os.write(in_fd, (json.dumps({"cmd": cmd, "env": env}) + "\n\n").encode())
            while b"\n\n" not in buf:
                select.select([out_fd], [], [], 0.05)
                try:
                    chunk = os.read(out_fd, 1 << 20)
                except BlockingIOError:
                    continue
                if chunk:
                    buf += chunk
                elif _read(f"/proc/{pid}/stat").split(") ")[-1][:1] in ("Z", ""):
                    raise RuntimeError(f"fork child {pid} died")
                else:
                    time.sleep(0.001)
            raw, buf = buf.split(b"\n\n", 1)
            resp = json.loads(raw)
            responses.append(resp)
            env = resp.get("env", env)
        seconds = time.monotonic() - t
        rollup = _read(f"/proc/{pid}/smaps_rollup")
        stats = {
            "child_pid": pid,
            "child_private_dirty_kib_end": _kib(rollup, "Private_Dirty"),
            "child_rss_kib_end": _kib(rollup, "Rss"),
            "child_native": NATIVE_LIB in _read(f"/proc/{pid}/maps"),
            "child_cpu_s": cpu_seconds(pid),
        }
        os.close(in_fd)
        os.close(out_fd)
        self.command(f"WAIT {pid}")
        for p in (in_fifo, out_fifo):
            p.unlink()
        tmp.rmdir()
        return seconds, responses, stats

    def close(self) -> None:
        try:
            self.command("QUIT")
            self.proc.wait(timeout=30)
        except Exception:
            self.proc.kill()
            self.proc.wait()


class ForkArm:
    name = "fork"

    def __init__(self, env: dict, native: bool, binary: Path, logdir: Path, preload: str, serial: bool):
        self.serial = serial
        self.env = {**env, "LEAN_SYSROOT": str(TOOLCHAIN), "LEAN_PATH": lean_path(env)}
        if native:
            self.env["LD_PRELOAD"] = preload
        self.native = native
        self.binary = binary
        self.logdir = logdir

    def options_command(self) -> str:
        return "".join(f"set_option {o}\n" for o in [*LAKE_OPTIONS, *([] if self.serial else ["Elab.async true"])])

    def check(self, parent: ForkParent, rel: str, text: str, header_lines: int, scenario: str) -> Check:
        _, body, _ = split_header(text)
        # In the whole file the blank lines after the imports trail the last import token. Sent as leading
        # whitespace of the first body command, the whitespace linter flags them and the header linter then stays
        # silent, so they are dropped and counted into the line offset.
        command = body.lstrip()
        offset = header_lines + body[: len(body) - len(command)].count("\n")
        seconds, responses, stats = parent.check([self.options_command(), command])
        options, result = responses
        # set_option commands draw lints that lake's -D options do not (longFile's "default value" nag); they are
        # kept for the record but are not part of the file's verdict.
        stats["options_messages"] = [first_line(m["data"]) for m in options.get("messages", [])]
        if "env" not in result:
            diags = [Diag("error", 0, f"REPL failure: {first_line(result.get('message', result))}")]
        else:
            diags = [
                Diag(m["severity"], m["pos"]["line"] + offset, first_line(m["data"]))
                for m in result.get("messages", [])
            ]
        return Check(self.name, self.native, rel, scenario, seconds, diags, stats)

    def start(self, rel: str) -> ForkParent:
        header, _, _ = split_header(Path(rel).read_text())
        return ForkParent(self.binary, self.env, header, self.logdir / f"{rel.replace('/', '.')}.parent.log")

    def run_file(self, rel: str, text: str, out: Path) -> None:
        _, _, header_lines = split_header(text)
        parent = self.start(rel)
        try:
            cold = self.check(parent, rel, text, header_lines, "cold")
            cold.parts.update(parent_ready=parent.ready_seconds, first_check=cold.seconds, banner=parent.banner)
            cold.seconds += parent.ready_seconds
            emit(out, cold)
            for scenario in SCENARIOS[1:]:
                emit(out, self.check(parent, rel, scenario_text(text, scenario), header_lines, scenario))
        finally:
            parent.close()

    def open_all(self, rels: list[str], out: Path) -> list[ForkParent]:
        parents = []
        for rel in rels:
            parents.append(self.start(rel))
            emit(
                out,
                {
                    "kind": "parent-ready",
                    "arm": self.name,
                    "native": self.native,
                    "file": rel,
                    "seconds": parents[-1].ready_seconds,
                    "banner": parents[-1].banner,
                },
            )
        time.sleep(2)
        return parents


def lean_path(env: dict) -> str:
    return subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"], env=env, capture_output=True, text=True, check=True
    ).stdout.strip()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--arm", choices=["lake", "beam", "fork"], required=True)
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--all-open", action="store_true", help="memory with every file open at once")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--fork-dir", type=Path, help="output of build_fork_repl.sh")
    ap.add_argument(
        "--fork-serial", action="store_true", help="leave Elab.async unset in fork children, as the REPL does"
    )
    ap.add_argument(
        "--warm-cache", action="store_true", help="only read every file the modules import into the page cache"
    )
    ap.add_argument("files", nargs="+")
    args = ap.parse_args()

    view = json.loads(Path(".lake/tauceti-mathlib/view.json").read_text())
    preload = (LOGIN / ".cache/leanmr/native" / view["key"] / "preload.txt").read_text().strip()
    env = dict(os.environ)
    toolchain = native_toolchain(preload) if args.native else TOOLCHAIN
    if args.native and args.arm == "lake":
        env["LEAN"] = str(toolchain / "bin/lean")
        env["LAKE_OVERRIDE_LEAN"] = "true"
    binaries = {str(tc / "bin" / b) for tc in {TOOLCHAIN, toolchain} for b in ("lean", "lake", *BEAM_COMPONENTS)}
    if args.arm == "fork":
        binary = args.fork_dir / ("fork_repl_dyn" if args.native else "fork_repl_static")
        binaries.add(str(binary))
        logdir = args.out.parent / "logs"
        logdir.mkdir(parents=True, exist_ok=True)
        arm = ForkArm(env, args.native, binary, logdir, preload, args.fork_serial)
    else:
        arm = LakeArm(env, args.native) if args.arm == "lake" else BeamArm(env, args.native, toolchain)

    if args.warm_cache:
        for rel in args.files:
            setup = json.loads(
                subprocess.run(["lake", "setup-file", rel], env=env, capture_output=True, text=True, check=True).stdout
            )
            paths = [f for arts in setup["importArts"].values() for group in arts for f in group]
            size = sum(len(Path(f).read_bytes()) for f in paths)
            print(f"warm {rel}: {len(paths)} files, {size >> 20} MiB", flush=True)
        return 0
    texts = {rel: Path(rel).read_text() for rel in args.files}
    with Sampler(binaries) as sampler:
        if args.all_open:
            if args.arm == "beam":
                arm.open_all(args.files, args.out)
                emit(args.out, sampler.record(arm.name, args.native, "all-open"))
                arm.stop()
            else:
                parents = arm.open_all(args.files, args.out)
                emit(args.out, sampler.record(arm.name, args.native, "all-open"))
                for p in parents:
                    p.close()
            return 0
        for rel, text in texts.items():
            sampler.reset()
            arm.run_file(rel, text, args.out)
            emit(args.out, sampler.record(arm.name, args.native, rel))
            assert Path(rel).read_text() == text, f"{rel} not restored"
    return 0


if __name__ == "__main__":
    sys.exit(main())
