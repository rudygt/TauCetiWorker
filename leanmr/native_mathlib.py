"""Native shared libraries for each shared Mathlib build, compiled from the C code in Mathlib's cache.

A pool entry (`<pool>/entries/<key>/build/<pkg>/ir/**/*.c`) carries the C code of every module. This
compiles it the way Lake builds `<lib>:shared` (`leanc -O3 -DNDEBUG -DLEAN_EXPORTING`, one shared
library per package, linked against its dependencies) and publishes the libraries under
`~/.cache/leanmr/native/<key>/`. Its `preload.txt` is the list `tauceti-lean` and the round's
leanboost session preload, so the interpreter calls compiled Mathlib code: checking measured 2.35x
faster with byte-identical output. The pool entry itself stays untouched.

Objects are content-addressed by the toolchain's identity, the flags and the C source, and shared by
every key: a new Mathlib pin recompiles only the modules whose C changed. A round starts a build in
the background when its key has none (`start_background`); `collect` removes the builds of keys the
pool no longer holds, and objects no build uses.

A `disabled` file in the native root turns native Mathlib off for every round, and its text says
why (`--disable REASON`, `--enable`); LEANMR_NO_NATIVE=1 does the same for one process tree.

Usage: python -m leanmr.native_mathlib [--key KEY] [--pool POOL] [--jobs N] [--toolchain DIR]
       python -m leanmr.native_mathlib --disable REASON | --enable
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import fcntl
import hashlib
import json
import os
import pwd
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

# Dependencies first: each library links against the ones before it.
ORDER = ("batteries", "Qq", "aesop", "plausible", "proofwidgets", "Cli", "importGraph", "LeanSearchClient", "mathlib")
# The library each package's `:shared` target links. A package's cache can also carry C for other
# targets (Mathlib's `Cache` tool), which would collide with the library's own symbols.
LIBRARY_ROOT = {
    "batteries": "Batteries",
    "Qq": "Qq",
    "aesop": "Aesop",
    "plausible": "Plausible",
    "proofwidgets": "ProofWidgets",
    "Cli": "Cli",
    "importGraph": "ImportGraph",
    "LeanSearchClient": "LeanSearchClient",
    "mathlib": "Mathlib",
}
LEANC_ARGS = ("-O3", "-DNDEBUG", "-DLEAN_EXPORTING")
RETRY_SECONDS = 6 * 3600  # rounds start a failed key's build again after this long
OBJECT_MAX_AGE = 86400  # an object no build lists is kept this long: a running build may need it
KEY = re.compile(r"[0-9a-f]{64}")


class BuildError(Exception):
    pass


class Busy(Exception):
    """Another process is building this key."""


def _login_home() -> Path:
    return Path(pwd.getpwuid(os.getuid()).pw_dir)  # $HOME is the worker's isolated home in a round


def native_root(env=None) -> Path:
    env = os.environ if env is None else env
    return Path(env.get("LEANMR_NATIVE_ROOT") or _login_home() / ".cache/leanmr/native")


def default_pool(env=None) -> Path:
    from tauceti_worker import shared_mathlib

    return shared_mathlib.layout(shared_mathlib.root(env))


def disabled(env=None) -> str | None:
    """Why native Mathlib is off, or None while it is on."""
    env = os.environ if env is None else env
    if env.get("LEANMR_NO_NATIVE") == "1":
        return "LEANMR_NO_NATIVE=1"
    try:
        return (native_root(env) / "disabled").read_text().strip() or "disabled"
    except OSError:
        return None


def preload(key: str, env=None) -> str | None:
    """The LD_PRELOAD list published for ``key``, or None while it has no build."""
    try:
        return (native_root(env) / key / "preload.txt").read_text().strip() or None
    except OSError:
        return None


def _locked(path: Path) -> bool:
    try:
        with path.open("a") as f:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    except OSError:
        return False
    return False


def state(key: str, env=None, now: float | None = None) -> str:
    """``built``, ``building``, ``failed`` (less than RETRY_SECONDS ago) or ``missing``."""
    root = native_root(env)
    if preload(key, env):
        return "built"
    if not root.is_dir():
        return "missing"
    if _locked(root / f"{key}.lock"):
        return "building"
    with contextlib.suppress(OSError):
        if (root / f"{key}.failed").stat().st_mtime > (time.time() if now is None else now) - RETRY_SECONDS:
            return "failed"
    return "missing"


def build_log(key: str, env=None) -> Path:
    return native_root(env) / f"{key}.log"


def start_background(key: str, pool: Path, env=None) -> subprocess.Popen:
    """Build ``key`` in a detached, lowest-priority process that outlives the round."""
    env = dict(os.environ if env is None else env)
    env.pop("LD_PRELOAD", None)
    here = str(Path(__file__).resolve().parents[1])  # makes `leanmr` importable from a checkout too
    env["PYTHONPATH"] = os.pathsep.join(p for p in (here, env.get("PYTHONPATH")) if p)
    log = build_log(key, env)
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("ab") as out:
        return subprocess.Popen(
            ["nice", "-n", "19", sys.executable, "-m", "leanmr.native_mathlib", "--key", key, "--pool", str(pool)],
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )


def find_toolchain(abi: str, env=None) -> Path:
    """The installed toolchain whose `lean --version` is the entry's ``abi``: only its `lean.h` and
    runtime match the C code and the `lean` that loads the libraries."""
    env = os.environ if env is None else env
    toolchains = Path(env.get("ELAN_HOME") or _login_home() / ".elan") / "toolchains"
    version = re.match(r"Lean \(version ([^,]+),", abi)
    guess = toolchains / f"leanprover--lean4---v{version[1]}" if version else None
    candidates = [guess] if guess else []
    candidates += sorted(p for p in toolchains.glob("*") if p != guess) if toolchains.is_dir() else []
    for tc in candidates:
        lean = tc / "bin" / "lean"
        if not (lean.is_file() and (tc / "bin" / "leanc").is_file()):
            continue
        with contextlib.suppress(OSError, subprocess.SubprocessError):
            out = subprocess.run([str(lean), "--version"], capture_output=True, text=True, timeout=60)
            if out.stdout.strip() == abi:
                return tc
    raise BuildError(f"no toolchain under {toolchains} reports {abi!r}")


def object_digest(abi: str, source: bytes) -> str:
    h = hashlib.sha256()
    for part in (abi.encode(), " ".join(LEANC_ARGS).encode(), source):
        h.update(len(part).to_bytes(8, "little"))
        h.update(part)
    return h.hexdigest()


def object_path(root: Path, digest: str) -> Path:
    return root / "objects" / digest[:2] / f"{digest}.o"


def _compile(leanc: Path, c: Path, o: Path) -> tuple[bool, str]:
    """Compile ``c`` to ``o`` unless it is there; returns (compiled, error)."""
    if o.is_file():
        os.utime(o)  # in use: collect keeps recent objects that no published build lists yet
        return False, ""
    o.parent.mkdir(parents=True, exist_ok=True)
    tmp = o.with_name(f"{o.name}.{os.getpid()}.tmp")
    proc = subprocess.run(
        ["nice", "-n", "19", str(leanc), "-c", *LEANC_ARGS, "-o", str(tmp), str(c)], capture_output=True, text=True
    )
    if proc.returncode:
        tmp.unlink(missing_ok=True)
        return False, f"{c}: {proc.stderr[-2000:]}"
    tmp.replace(o)
    return True, ""


def _sources(ir: Path, pkg: str) -> list[Path]:
    lib = LIBRARY_ROOT[pkg]
    return sorted([*(ir / lib).rglob("*.c"), *([ir / f"{lib}.c"] if (ir / f"{lib}.c").is_file() else [])])


def _say(message: str) -> None:
    print(message, flush=True)


def build(key: str, pool: Path, *, env=None, jobs: int = 6, toolchain: Path | None = None, log=_say) -> Path:
    """Build and publish ``key``'s libraries; returns their directory. Raises Busy while another
    process builds it, and BuildError (after writing ``<key>.failed``) when it cannot be built."""
    root = native_root(env)
    root.mkdir(parents=True, exist_ok=True)
    final = root / key
    with (root / f"{key}.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Busy(key) from None
        if (final / "preload.txt").is_file():
            return final
        for stale in root.glob(f".{key}.*.tmp"):
            shutil.rmtree(stale, ignore_errors=True)
        work = root / f".{key}.{os.getpid()}.tmp"
        try:
            _build(key, Path(pool), root, work, final, env, jobs, toolchain, log)
        except Exception as error:
            failure = {"at": time.time(), "error": str(error)[-4000:]}
            (root / f"{key}.failed").write_text(json.dumps(failure) + "\n")
            if isinstance(error, BuildError):
                raise
            raise BuildError(str(error)) from error
        finally:
            shutil.rmtree(work, ignore_errors=True)
        (root / f"{key}.failed").unlink(missing_ok=True)
        return final


def _build(key, pool, root, work, final, env, jobs, toolchain, log) -> None:
    started = time.monotonic()
    entry = pool / "entries" / key
    try:
        abi = json.loads((entry / "ready.json").read_text())["spec"]["abi"]
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise BuildError(f"{entry} is not a published pool entry ({error!r})") from None
    tc = Path(toolchain) if toolchain else find_toolchain(abi, env)
    leanc, runtime = tc / "bin" / "leanc", tc / "lib" / "lean"
    libdir = work / "lib"
    libdir.mkdir(parents=True)
    built: list[str] = []
    digests: set[str] = set()
    report: dict = {"key": key, "toolchain": str(tc), "abi": abi, "packages": {}}
    for pkg in ORDER:
        sources = _sources(entry / "build" / pkg / "ir", pkg)
        if not sources:
            continue
        t0 = time.monotonic()
        objects = []
        for c in sources:
            digest = object_digest(abi, c.read_bytes())
            digests.add(digest)
            objects.append(object_path(root, digest))
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as threads:
            results = list(threads.map(lambda pair: _compile(leanc, *pair), zip(sources, objects, strict=True)))
        errors = [err for _, err in results if err]
        if errors:
            raise BuildError(f"{len(errors)} of {len(sources)} {pkg} modules failed to compile; first:\n{errors[0]}")
        compiled = sum(done for done, _ in results)
        t1 = time.monotonic()
        name = f"{pkg}_native"
        rsp = work / f"{pkg}.rsp"
        rsp.write_text("".join(f"{o}\n" for o in objects))
        link = [
            str(leanc),
            "-shared",
            "-o",
            str(libdir / f"lib{name}.so"),
            f"@{rsp}",
            f"-L{libdir}",
            *[f"-l{dep}" for dep in built],
            f"-L{runtime}",
            "-lLake_shared",
            f"-Wl,-rpath,$ORIGIN:{runtime}",
        ]
        proc = subprocess.run(link, capture_output=True, text=True)
        rsp.unlink()
        if proc.returncode:
            raise BuildError(f"linking {pkg} failed:\n{proc.stderr[-3000:]}")
        built.append(name)
        report["packages"][pkg] = info = {
            "modules": len(sources),
            "compiled": compiled,
            "reused": len(sources) - compiled,
            "compile_s": round(t1 - t0, 1),
            "link_s": round(time.monotonic() - t1, 1),
            "lib_mib": round((libdir / f"lib{name}.so").stat().st_size / 2**20, 1),
        }
        log(f"native Mathlib {key[:12]}: {pkg} {info}")
    if "mathlib" not in report["packages"]:
        raise BuildError(f"{entry} has no Mathlib C code")
    report["seconds"] = round(time.monotonic() - started, 1)
    (work / "objects.txt").write_text("".join(f"{d}\n" for d in sorted(digests)))
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    # Written last, naming where the libraries will be: its presence means a complete build.
    preload_list = [str(runtime / "libLake_shared.so"), *(str(final / "lib" / f"lib{n}.so") for n in built)]
    (work / "preload.txt").write_text(":".join(preload_list) + "\n")
    if final.exists():  # an incomplete build from before this layout: replace it whole
        shutil.rmtree(final)
    work.rename(final)
    log(f"native Mathlib {key[:12]}: published {final / 'preload.txt'} in {report['seconds']}s")


def collect(alive, *, env=None, now: float | None = None, dry_run: bool = False) -> list[str]:
    """Remove the builds of keys not in ``alive``, interrupted builds, and objects that no remaining
    build lists and are older than OBJECT_MAX_AGE; returns the removed paths. A key being built is
    left alone."""
    root = native_root(env)
    if not root.is_dir():
        return []
    now = time.time() if now is None else now
    alive = set(alive)
    removed: list[str] = []

    def remove(path: Path) -> None:
        removed.append(str(path))
        if not dry_run:
            (shutil.rmtree if path.is_dir() and not path.is_symlink() else Path.unlink)(path)

    for path in sorted(root.iterdir()):
        name = path.name
        interrupted = name.startswith(".") and name.endswith(".tmp")
        key = name.split(".")[1 if interrupted else 0]
        if not KEY.fullmatch(key) or (key in alive and not interrupted) or _locked(root / f"{key}.lock"):
            continue
        with contextlib.suppress(FileNotFoundError):
            remove(path)
    gone = set(removed)
    used: set[str] = set()
    for listing in root.glob("*/objects.txt"):
        if str(listing.parent) not in gone:
            used.update(listing.read_text().split())
    for obj in sorted((root / "objects").glob("*/*")):
        with contextlib.suppress(FileNotFoundError):
            if obj.name.split(".")[0] not in used and obj.stat().st_mtime < now - OBJECT_MAX_AGE:
                remove(obj)
    return removed


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--key", default=os.environ.get("TAUCETI_SHARED_MATHLIB_KEY"))
    ap.add_argument("--pool", type=Path, default=None, help="the shared Mathlib pool layout (default: the worker's)")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--toolchain", type=Path, default=None, help="default: the one matching the entry's Lean")
    ap.add_argument("--disable", metavar="REASON", help="turn native Mathlib off for every round, saying why")
    ap.add_argument("--enable", action="store_true", help="turn it back on")
    args = ap.parse_args(argv)
    switch = native_root() / "disabled"
    if args.disable:
        switch.parent.mkdir(parents=True, exist_ok=True)
        switch.write_text(args.disable.strip() + "\n")
        print(f"native Mathlib is off: {switch}")
        return 0
    if args.enable:
        switch.unlink(missing_ok=True)
        print("native Mathlib is on")
        return 0
    if not args.key:
        ap.error("--key is required outside a round (TAUCETI_SHARED_MATHLIB_KEY)")
    try:
        build(args.key, args.pool or default_pool(), jobs=args.jobs, toolchain=args.toolchain)
    except Busy:
        print(f"native Mathlib {args.key[:12]}: another process is building it", file=sys.stderr)
        return 0
    except BuildError as error:
        print(f"native Mathlib {args.key[:12]}: build failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
