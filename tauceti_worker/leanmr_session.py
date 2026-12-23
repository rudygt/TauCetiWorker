"""The round's Lean session for the agent's checks, goals and tactic trials (TAUCETI_LEANMR=1).

One leanboost session daemon per round (`leanboost.session serve`), started inside the shared-Mathlib
view, keeps a warm Lean process per import header with a checkpoint after every command of each
file it has checked. The agent runs in the daemon's mount namespace rather than a second mount of
the view. `leanmr-check` then elaborates a file only from its first edited command, or only the
edited proof when its statement is unchanged; `leanmr-goals` and `leanmr-try` show the goals at a
tactic line and run a replacement tactic there without editing the file.
"""

from __future__ import annotations

import contextlib
import importlib.util
import json
import math
import os
import pwd
import re
import shlex
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from leanmr import native_mathlib

from . import shared_mathlib
from .shared_mathlib import lease_fds

ENABLE = "TAUCETI_LEANMR"
SESSION = "LEANMR_SESSION_DIR"
VERIFIED = "LEANMR_VERIFIED"  # the trees `leanmr-verify` passed on in this round, for `git-safe-push`
ROOT = "LEANMR_ROOT"
NO_START = "LEANBOOST_SESSION_NO_START"
CONFIG = "LEANBOOST_CONFIG"
REMOTE_SETUP_SECONDS = 1200  # a Mathlib bump: the server downloads and unpacks all of it
READY_SECONDS = 60.0
INDEX_SECONDS = 1800.0  # a checkout's first index on a slower host; later rounds rescan only what was rebuilt
STOP_SECONDS = 15.0
STALE_SECONDS = 7 * 3600  # longer than a round may run
PREPARE_SECONDS = 60.0  # then the server stops: an agent's own build may be waiting
SOCKET = "session.sock"
# The longest socket path leanboost listens on as given: a Unix socket path holds 107 bytes, and it first
# binds a temporary name up to 12 longer. Past that it listens on an alias in /tmp, where `_request` does not look.
SOCKET_PATH_MAX = 95
REMOTE_ENV_KEYS = (
    "LEANBOOST_ENGINE",
    "LEANBOOST_REMOTE",
    "LEANBOOST_REMOTE_SSH",
    "LEANBOOST_REMOTE_BACKEND",
    "LEANBOOST_REMOTE_DIR",
    "LEANBOOST_REMOTE_TOKEN",
    "LEANBOOST_REMOTE_ARTIFACTS",
    "TAUCETI_LEANBOOST_REMOTE",
    "TAUCETI_LEANBOOST_REMOTE_SSH",
    "TAUCETI_LEANBOOST_REMOTE_BACKEND",
    "TAUCETI_LEANBOOST_REMOTE_DIR",
    "TAUCETI_LEANBOOST_REMOTE_TOKEN",
    "TAUCETI_LEANBOOST_REMOTE_ARTIFACTS",
)


def enabled(env) -> bool:
    return env.get(ENABLE) == "1"


def remote_env(env=os.environ) -> dict[str, str]:
    """Remote leanboost engine settings for the session daemon only (never passed to the agent).

    Configured by `TAUCETI_LEANBOOST_REMOTE` (or `LEANBOOST_REMOTE`), with optional `*_SSH`,
    `*_BACKEND`, `*_DIR`, `*_TOKEN` and `*_ARTIFACTS` (the public TauCeti cache, from which the server then
    downloads built modules instead of getting them from here) overrides. Empty when remote execution is not enabled."""
    target = (env.get("TAUCETI_LEANBOOST_REMOTE") or env.get("LEANBOOST_REMOTE") or "").strip()
    if not target:
        return {}
    out = {"LEANBOOST_ENGINE": "remote", "LEANBOOST_REMOTE": target}
    for suffix in ("SSH", "BACKEND", "DIR", "TOKEN", "ARTIFACTS"):
        val = (env.get(f"TAUCETI_LEANBOOST_REMOTE_{suffix}") or env.get(f"LEANBOOST_REMOTE_{suffix}") or "").strip()
        if val:
            out[f"LEANBOOST_REMOTE_{suffix}"] = val
    return out


def _login_home() -> Path:
    return Path(pwd.getpwuid(os.getuid()).pw_dir)


def leanmr_src(env=os.environ) -> Path:
    """LeanMR's source: its machine-wide lemma store (`leanmr-lookup`, the round's harvest)."""
    return Path(env.get("LEANMR_SRC") or _login_home() / "repos/misc/leanmr/src")


def leanboost_env(env=os.environ) -> dict[str, str] | None:
    """What to add to a process's environment to run leanboost (the session daemon, its lemma index, and
    `leanmr-check`/`-goals`/`-try`/`-lookup` behind them): nothing for the release the worker installs, or
    PYTHONPATH for the source tree LEANBOOST_SRC names instead. None when that leanboost is not there."""
    if src := env.get("LEANBOOST_SRC"):
        return {"PYTHONPATH": src} if (Path(src) / "leanboost" / "session.py").is_file() else None
    return {} if importlib.util.find_spec("leanboost") else None


def _index_timeout(env) -> float:
    raw = (env.get("TAUCETI_LEANMR_INDEX_TIMEOUT") or "").strip()
    if raw:
        try:
            value = float(raw)
            if math.isfinite(value) and value > 0:
                return value
        except ValueError:
            pass
    return INDEX_SECONDS


def native(env, log=print, *, start_background: bool = True) -> str | None:
    """The preload list of native Mathlib built for this round's Mathlib (`leanmr/native_mathlib.py`).
    Without one, a detached low-priority build starts when ``start_background`` is true, for later
    rounds; this round runs interpreted. leanboost on its own only finds a `lake build Mathlib:shared`."""
    key = env.get("TAUCETI_SHARED_MATHLIB_KEY")
    if not key or env.get("LEANBOOST_NATIVE_PRELOAD"):
        return None
    if why := native_mathlib.disabled(env):
        log(f"leanmr: native Mathlib is off ({why}); this round runs interpreted")
        return None
    if preload := native_mathlib.preload(key, env):
        log(f"leanmr: native Mathlib loaded ({key[:12]})")
        return preload
    where = native_mathlib.build_log(key, env)
    status = native_mathlib.state(key, env)
    if status == "missing":
        if not start_background:
            return None
        try:
            native_mathlib.start_background(key, shared_mathlib.layout(shared_mathlib.root(env)), env)
            status = f"is being built in the background ({where})"
        except OSError as error:
            status = f"could not start building ({error})"
    elif status == "building":
        status = f"is being built by an earlier round ({where})"
    else:
        hours = native_mathlib.RETRY_SECONDS // 3600
        status = f"failed to build (see {where}); a round retries {hours} h after the failure"
    log(f"leanmr: no native Mathlib for {key[:12]} yet: it {status}; this round runs interpreted")
    return None


def _start_native_background(env, log=print) -> None:
    """Start a missing native Mathlib build after synchronous startup work (such as lemma indexing)
    finishes, so background C compilation does not starve the round's first index."""
    key = env.get("TAUCETI_SHARED_MATHLIB_KEY")
    if not key or env.get("LEANBOOST_NATIVE_PRELOAD") or native_mathlib.disabled(env):
        return
    if native_mathlib.state(key, env) != "missing":
        return
    where = native_mathlib.build_log(key, env)
    try:
        native_mathlib.start_background(key, shared_mathlib.layout(shared_mathlib.root(env)), env)
        status = f"is being built in the background ({where})"
    except OSError as error:
        status = f"could not start building ({error})"
    log(f"leanmr: no native Mathlib for {key[:12]} yet: it {status}; this round runs interpreted")


def _fresh_session_dir(state: Path) -> Path:
    """A new private directory for this round's session, after removing ones no live round owns."""
    root = state / "leanmr-sessions"
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    cutoff = time.time() - STALE_SECONDS
    for old in root.iterdir():
        with contextlib.suppress(OSError):
            if old.is_dir() and old.stat().st_mtime < cutoff:
                shutil.rmtree(old)
    path = root / f"{os.getpid()}-{time.time_ns() // 1_000_000}"
    if len(os.fsencode(path / SOCKET)) > SOCKET_PATH_MAX:
        return Path(tempfile.mkdtemp(prefix="leanmr-session-"))
    path.mkdir(mode=0o700)
    return path


def _request(sessions: Path, req: dict, timeout: float) -> dict:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
        s.settimeout(timeout)
        s.connect(str(sessions / SOCKET))
        s.sendall(json.dumps(req).encode() + b"\n")
        return json.loads(s.makefile("rb").readline() or b"{}")


def _namespace_pid(pid: int) -> int | None:
    """The first process under ``pid`` in another mount namespace (the view's sandbox), if any."""
    mine = os.readlink("/proc/self/ns/mnt")
    todo = [pid]
    while todo:
        current = todo.pop(0)
        with contextlib.suppress(OSError, ValueError):
            if os.readlink(f"/proc/{current}/ns/mnt") != mine:
                return current
            for task in os.listdir(f"/proc/{current}/task"):
                todo += map(int, Path(f"/proc/{current}/task/{task}/children").read_text().split())
    return None


def _exited(pid: int) -> bool:
    """Has ``pid`` exited? A zombie has already left its namespaces."""
    try:
        return Path(f"/proc/{pid}/stat").read_text().rsplit(") ", 1)[1].startswith("Z")
    except (OSError, IndexError):
        return True


def _stop(proc: subprocess.Popen, sessions: Path) -> None:
    inside = _namespace_pid(proc.pid) if proc.poll() is None else None
    if proc.poll() is None:
        asked = False
        with contextlib.suppress(OSError, ValueError):
            _request(sessions, {"op": "quit"}, 5.0)
            asked = True
        # A daemon that never received the request gets no grace period.
        for sig in ((None,) if asked else ()) + (signal.SIGTERM, signal.SIGKILL):
            if sig is not None:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, sig)
            try:
                proc.wait(timeout=STOP_SECONDS)
                break
            except subprocess.TimeoutExpired:
                continue
    # The daemon's Lean processes share its process group; none may outlive it, or keep its mount.
    with contextlib.suppress(ProcessLookupError):
        os.killpg(proc.pid, signal.SIGKILL)
    # The agent may mount the view next, so the daemon's mount must be gone first.
    deadline = time.monotonic() + STOP_SECONDS
    while inside and not _exited(inside) and time.monotonic() < deadline:
        time.sleep(0.05)


def index_lemmas(prefix: list[str], cwd: Path, env: dict, logdir: Path, log=print) -> None:
    """Bring leanboost's lemma index of the checkout up to date for `leanmr-lookup`: Lean, Mathlib and
    the TauCeti modules built here. About a second when nothing was rebuilt; several minutes for a
    checkout's first index. It runs in the daemon's mount, and nothing it starts outlives it. Never
    fails the round: `leanmr-lookup` then searches the index as it was."""
    command = [*prefix, sys.executable, "-m", "leanboost.lemmas", "index", "--checkout", str(cwd), "--json"]
    timeout = _index_timeout(env)
    started = time.monotonic()
    with (logdir / "leanboost-index.log").open("w") as output:
        proc = subprocess.Popen(
            command,
            cwd=cwd,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=output,
            text=True,
            start_new_session=True,
        )
        try:
            out, _ = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            output.write(f"timed out after {timeout:.0f}s\n")
            log(f"leanmr: lemma index not updated within {timeout:.0f}s; leanmr-lookup uses the index as it was")
            return
        except BaseException:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            raise
        finally:
            if proc.stdout is not None:
                proc.stdout.close()
        output.write(out)
    try:
        report = json.loads(out.strip().splitlines()[-1]) if proc.returncode == 0 else None
    except (ValueError, IndexError):
        report = None
    if not isinstance(report, dict):
        log(f"leanmr: lemma index not updated (exit {proc.returncode}, see {logdir / 'leanboost-index.log'})")
        return
    log(
        f"leanmr: lemma index up to date in {time.monotonic() - started:.1f}s: rescanned {report.get('scanned')} "
        f"of {report.get('built')} built modules, {report.get('theorems')} theorems"
    )


def remote_ready(remote: dict[str, str], cwd: Path, env: dict, logdir: Path, log=print) -> bool:
    """Whether the remote can serve this checkout; if not, the round runs Lean here.

    `remote setup` starts the server and installs the checkout's toolchain and dependencies. That takes seconds
    when they are there, and minutes after a Mathlib bump, which an agent would otherwise see as failing checks."""
    out = logdir / "leanboost-remote.log"
    started = time.monotonic()
    cmd = [sys.executable, "-m", "leanboost.session", "remote", "setup", "--root", str(cwd), "--no-native", "--no-warm"]
    try:
        with out.open("wb") as output:
            code = subprocess.run(
                cmd,
                cwd=cwd,
                env={**env, **remote},
                stdin=subprocess.DEVNULL,
                stdout=output,
                stderr=subprocess.STDOUT,
                timeout=REMOTE_SETUP_SECONDS,
            ).returncode
        reason = f"exit {code}"
    except subprocess.TimeoutExpired:
        code, reason = 1, f"no answer in {REMOTE_SETUP_SECONDS} s"
    except OSError as exc:
        code, reason = 1, str(exc)
    if code:
        log(f"leanmr: remote {remote['LEANBOOST_REMOTE']} is not usable ({reason}, see {out}); running Lean here")
        return False
    log(f"leanmr: remote {remote['LEANBOOST_REMOTE']} ready in {time.monotonic() - started:.0f}s")
    return True


def _unchanged_imports(cwd: Path) -> tuple[str, list[str]] | None:
    """The commit the round's branch started from, and the library modules its changed files import but do not change."""

    def git(*args: str) -> list[str]:
        done = subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True, timeout=60)
        return done.stdout.splitlines()

    base = git("merge-base", "HEAD", "origin/main")[0]
    changed = git("diff", "--name-only", "--diff-filter=d", base, "--", "TauCeti/*.lean")
    imports: set[str] = set()
    for name in changed:
        text = (cwd / name).read_text(encoding="utf-8")
        imports.update(re.findall(r"^(?:public )?(?:meta )?import (?:all )?(TauCeti\.\S+)", text, re.MULTILINE))
    sources = {module: module.replace(".", "/") + ".lean" for module in imports}
    unchanged = sorted(m for m, f in sources.items() if f not in changed and (cwd / f).is_file())
    if not unchanged:  # a new branch: any module makes the server get ready
        first = next((f for f in git("ls-files", "TauCeti/*.lean") if (cwd / f).is_file()), None)
        unchanged = [first.removesuffix(".lean").replace("/", ".")] if first else []
    return (base, unchanged) if unchanged else None


def _prepare_remote(sessions: Path, cwd: Path, log=print) -> None:
    """Have the server check out this round's commit and get the modules its files need, while the agent still reads.

    Else the first check that needs a build waits for that, about half a minute. Nothing depends on this: it only
    fills the server's checkout and cache."""
    started = time.monotonic()
    try:
        if not (found := _unchanged_imports(cwd)):
            return
        base, modules = found
        request = {"op": "build", "base": base, "targets": [f"+{m}" for m in modules], "iofail": False}
        done = _request(sessions, {**request, "timeout": PREPARE_SECONDS}, PREPARE_SECONDS)
        what = (
            "ready for this round"
            if done.get("ok")
            else f"not prepared ({str(done.get('error')).splitlines()[-1][:200]})"
        )
    except (OSError, ValueError, IndexError, subprocess.SubprocessError) as error:
        what = f"not prepared ({type(error).__name__}: {error})"
    if (sessions / SOCKET).exists():  # else the round is over
        log(f"leanmr: remote server {what} after {time.monotonic() - started:.0f}s")


def _round_lake(sessions: Path, env: dict) -> Path | None:
    """A directory with a `lake` that checks `lake build <modules>` in the round's session (`scripts/leanmr-lake`) and
    passes everything else to the real one. For the agent's PATH only: the daemon needs the real `lake`.

    It takes its own directory off the PATH first: the worker's `lake` wrapper runs the next `lake` it finds there."""
    lake = shutil.which("lake", path=env.get("PATH"))
    if lake is None:
        return None
    stand_in = Path(__file__).resolve().parent / "scripts" / "leanmr-lake"
    if not stand_in.is_file():
        stand_in = Path(__file__).resolve().parents[1] / "scripts" / "leanmr-lake"
    directory = sessions / "bin"
    directory.mkdir()
    script = directory / "lake"
    script.write_text(
        "#!/bin/sh\n"
        "set -f; IFS=:; rest=\n"
        f'for dir in $PATH; do [ "$dir" = {shlex.quote(str(directory))} ] || rest=$rest${{rest:+:}}$dir; done\n'
        "unset IFS; set +f; PATH=$rest; export PATH\n"
        'if [ "$1" = build ] && [ "$LEANMR_LAKE" != real ]; then\n'
        f'  exec {shlex.join([sys.executable, str(stand_in), lake])} "$@"\n'
        "fi\n"
        f'exec {shlex.quote(lake)} "$@"\n'
    )
    script.chmod(0o755)
    return directory


@contextlib.contextmanager
def session(cwd: Path, env: dict, prefix, logdir: Path, log=print):
    """Own the round's session for the agent's lifetime; yields ``agent_prefix()``, the
    prefix each agent launch runs under.

    The daemon runs under the view prefix so its Lean processes see the shared Mathlib build. The
    agent then joins the daemon's mount namespace instead of mounting the view a second time: two
    live mounts of one overlay upper are undefined behaviour, and the agent's mount broke the
    daemon's copy-ups, so every Lake build the daemon ran to restore imports failed. While no daemon
    lives, the agent mounts the view itself. The daemon is stopped before the caller's round-end
    relink, which needs a quiescent checkout."""
    view = list(prefix or [])
    remote = remote_env(env)
    for key in REMOTE_ENV_KEYS:
        env.pop(key, None)
    # leanboost >= 0.7 falls back to ~/.config/leanboost/config.toml for the engine and remote settings
    # (`leanboost-session remote use`). A round takes them only from the variables above, so a remote saved
    # for interactive use cannot move a local round's daemon or agent checks to it.
    env[CONFIG] = os.devnull
    leanboost = leanboost_env(env)
    if not (enabled(env) and view and leanboost is not None):
        yield lambda: view
        return
    sessions = _fresh_session_dir(Path(env["TAUCETI_VERIFY_STATE"]))
    verified = Path(env["TAUCETI_VERIFY_STATE"]).resolve() / "leanmr-verified"
    verified.unlink(missing_ok=True)
    daemon_log = logdir / "leanmr-session.log"
    if remote and not remote_ready(remote, cwd, {**env, **leanboost}, logdir, log):
        remote = {}
    preload = None if remote else native(env, log, start_background=False)
    serve = [
        sys.executable,
        "-m",
        "leanboost.session",
        "serve",
        "--session-dir",
        str(sessions),
        "--root",
        str(cwd),
        "--idle",
        "0",
    ]
    with daemon_log.open("wb") as output:
        proc = subprocess.Popen(
            [*view, *serve],
            cwd=cwd,
            # The agent must not act on leanboost's `leanboost-session native` hint: Mathlib is the
            # shared read-only build, and its native code comes from leanmr/native_mathlib.py.
            # Remote SSH settings stay strictly on the daemon process and are scrubbed from `env`.
            env={
                **env,
                **leanboost,
                **remote,
                "LEANBOOST_NATIVE_HINT": "0",
                **({"LEANBOOST_NATIVE_PRELOAD": preload} if preload else {}),
            },
            stdin=subprocess.DEVNULL,
            stdout=output,
            stderr=subprocess.STDOUT,
            pass_fds=lease_fds(env),
            start_new_session=True,
        )

    path = env.get("PATH")
    if env.get("LEANMR_PUSH_GATE", "1") != "0":
        env[VERIFIED] = str(verified)

    def leave():
        for key in (SESSION, ROOT, NO_START):
            env.pop(key, None)
        if path is not None:
            env["PATH"] = path
        _stop(proc, sessions)

    try:
        deadline = time.monotonic() + READY_SECONDS
        ready = False
        while not ready and proc.poll() is None and time.monotonic() < deadline:
            with contextlib.suppress(OSError, ValueError):
                ready = _request(sessions, {"op": "ping"}, 2.0).get("ok") is True
            if not ready:
                time.sleep(0.1)
        namespace = None
        if ready and (inside := _namespace_pid(proc.pid)):
            with contextlib.suppress(OSError):
                namespace = os.readlink(f"/proc/{inside}/ns/mnt")
        if not namespace:
            reason = "has no mount namespace the agent can join" if ready else "did not start"
            log(f"leanmr: session {reason}; agents fall back to lake build (see {daemon_log})")
            leave()
            if not remote and preload is None:
                _start_native_background(env, log)
            yield lambda: view
            return
        joined = ["nsenter", "-t", str(inside), "-U", "-m", "--preserve-credentials", "--", "env", "-C", str(cwd)]

        def agent_prefix():
            with contextlib.suppress(OSError):
                if proc.poll() is None and os.readlink(f"/proc/{inside}/ns/mnt") == namespace:
                    return joined
            log(f"leanmr: session exited; the agent mounts the view itself (see {daemon_log})")
            leave()
            return view

        env.update({SESSION: str(sessions), ROOT: str(cwd), NO_START: "1"})
        where = f"{sessions}; remote={remote['LEANBOOST_REMOTE']}" if remote else str(sessions)
        log(f"leanmr: session ready ({where}); the agent joins its mount namespace")
        if remote:
            threading.Thread(target=_prepare_remote, args=(sessions, cwd, log), daemon=True).start()
        index_lemmas(joined, cwd, {**env, **leanboost}, logdir, log)
        if not remote and preload is None:
            _start_native_background(env, log)
        if lake := _round_lake(sessions, env):
            env["PATH"] = f"{lake}{os.pathsep}{path}"
        yield agent_prefix
    finally:
        leave()
        env.pop(VERIFIED, None)
        shutil.rmtree(sessions, ignore_errors=True)
