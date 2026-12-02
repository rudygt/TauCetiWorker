"""The round's LeanMR session for the agent's checks, goals and tactic trials (TAUCETI_LEANMR=1).

One LeanMR session daemon per round (`leanmr.file_session serve`), started inside the shared-Mathlib
view, keeps a warm Lean process per import header with a checkpoint after every command of each
file it has checked. `leanmr-check` then elaborates a file only from its first edited command, or
only the edited proof when its statement is unchanged; `leanmr-goals` and `leanmr-try` show the goals
at a tactic line and run a replacement tactic there without editing the file.
"""

from __future__ import annotations

import contextlib
import json
import os
import pwd
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from .shared_mathlib import lease_fds

ENABLE = "TAUCETI_LEANMR"
SESSION = "LEANMR_SESSION_DIR"
ROOT = "LEANMR_ROOT"
READY_SECONDS = 60.0
STOP_SECONDS = 15.0
STALE_SECONDS = 7 * 3600  # longer than a round may run
SOCKET = "session.sock"


def enabled(env) -> bool:
    return env.get(ENABLE) == "1"


def leanmr_src(env=os.environ) -> Path:
    return Path(env.get("LEANMR_SRC") or Path(pwd.getpwuid(os.getuid()).pw_dir) / "repos/misc/leanmr/src")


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
    if len(os.fsencode(path / SOCKET)) > 100:  # a Unix socket path holds at most 108 bytes
        return Path(tempfile.mkdtemp(prefix="leanmr-session-"))
    path.mkdir(mode=0o700)
    return path


def _request(sessions: Path, req: dict, timeout: float) -> dict:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
        s.settimeout(timeout)
        s.connect(str(sessions / SOCKET))
        s.sendall(json.dumps(req).encode() + b"\n")
        return json.loads(s.makefile("rb").readline() or b"{}")


@contextlib.contextmanager
def session(cwd: Path, env: dict, prefix, logdir: Path, log=print):
    """Own the round's LeanMR session for the agent's lifetime; yields its directory or None.

    The daemon runs under the view prefix so its Lean processes see the shared Mathlib build, and it
    is stopped before the caller's round-end relink, which needs a quiescent checkout."""
    src = leanmr_src(env)
    if not (enabled(env) and prefix and (src / "leanmr" / "file_session.py").is_file()):
        yield None
        return
    sessions = _fresh_session_dir(Path(env["TAUCETI_VERIFY_STATE"]))
    daemon_log = logdir / "leanmr-session.log"
    serve = [sys.executable, "-m", "leanmr.file_session", "serve",
             "--session-dir", str(sessions), "--root", str(cwd), "--idle", "0"]
    with daemon_log.open("wb") as output:
        proc = subprocess.Popen(
            [*prefix, *serve],
            cwd=cwd,
            env={**env, "PYTHONPATH": str(src)},
            stdin=subprocess.DEVNULL,
            stdout=output,
            stderr=subprocess.STDOUT,
            pass_fds=lease_fds(env),
            start_new_session=True,
        )
    try:
        deadline = time.monotonic() + READY_SECONDS
        ready = False
        while not ready and proc.poll() is None and time.monotonic() < deadline:
            with contextlib.suppress(OSError, ValueError):
                ready = _request(sessions, {"op": "ping"}, 2.0).get("ok") is True
            if not ready:
                time.sleep(0.1)
        if not ready:
            log(f"leanmr: LeanMR session did not start; agents fall back to lake build (see {daemon_log})")
            yield None
            return
        env.update({SESSION: str(sessions), ROOT: str(cwd)})
        log(f"leanmr: LeanMR session ready ({sessions})")
        yield sessions
    finally:
        for key in (SESSION, ROOT):
            env.pop(key, None)
        if proc.poll() is None:
            with contextlib.suppress(OSError, ValueError):
                _request(sessions, {"op": "quit"}, 5.0)
            for sig in (None, signal.SIGTERM, signal.SIGKILL):
                if sig is not None:
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(proc.pid, sig)
                try:
                    proc.wait(timeout=STOP_SECONDS)
                    break
                except subprocess.TimeoutExpired:
                    continue
        # The daemon's Lean processes share its process group; none may outlive the round.
        with contextlib.suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
        shutil.rmtree(sessions, ignore_errors=True)
