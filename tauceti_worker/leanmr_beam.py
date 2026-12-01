"""A Lean Beam session for the agent's per-file checks (TAUCETI_LEANMR=1).

The Lean toolchain ships `lean-beam`, a broker over warm Lean language-server workers. One session
owner per round, started inside the shared-Mathlib view, lets `leanmr-check` re-check an edited
file in about a second instead of a `lake build <Module>` (measured on this host: 0.3 s against a
3.6 s median).
"""

from __future__ import annotations

import contextlib
import os
import signal
import subprocess
import time
from pathlib import Path

from .shared_mathlib import lease_fds

ENABLE = "TAUCETI_LEANMR"
SESSION = "LEANMR_BEAM_SESSION"
ROOT = "LEANMR_BEAM_ROOT"
BINARY = "LEANMR_BEAM"
READY_SECONDS = 90.0
STOP_SECONDS = 30.0


def enabled(env) -> bool:
    return env.get(ENABLE) == "1"


def binary(cwd: Path, env) -> Path | None:
    """`lean-beam` from the checkout's pinned toolchain, or None when that toolchain has none."""
    try:
        toolchain = (cwd / "lean-toolchain").read_text().strip()
    except OSError:
        return None
    slug = toolchain.replace("/", "--").replace(":", "---")
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    path = elan / "toolchains" / slug / "bin" / "lean-beam"
    return path if path.is_file() else None


def _private_dir(path: Path) -> Path:
    # Beam refuses a session directory that other users could read.
    path.mkdir(mode=0o700, parents=True, exist_ok=True)
    path.chmod(0o700)
    return path


def _running(log: Path) -> bool:
    try:
        return '"state":"running"' in log.read_text(errors="replace")
    except OSError:
        return False


@contextlib.contextmanager
def session(cwd: Path, env: dict, prefix, logdir: Path, log=print):
    """Own a Beam session for the agent's lifetime; yields the session directory or None.

    The owner runs under the view prefix so its Lean workers see the shared Mathlib build, and it
    is stopped before the caller's round-end relink, which needs a quiescent checkout."""
    beam = binary(cwd, env) if enabled(env) and prefix else None
    if beam is None:
        yield None
        return
    sessions = _private_dir(Path(env["TAUCETI_VERIFY_STATE"]) / "leanmr-beam")
    owner_log = logdir / "leanmr-beam.log"
    owner_log.write_bytes(b"")
    base = [str(beam), "--root", str(cwd), "--session-dir", str(sessions)]
    with owner_log.open("ab") as output:
        proc = subprocess.Popen(
            [*prefix, *base, "serve"],
            cwd=cwd,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=output,
            stderr=subprocess.STDOUT,
            pass_fds=lease_fds(env),
            start_new_session=True,
        )
    try:
        deadline = time.monotonic() + READY_SECONDS
        while not _running(owner_log) and proc.poll() is None and time.monotonic() < deadline:
            time.sleep(0.2)
        if not _running(owner_log):
            log(f"leanmr: Lean Beam session did not start; agents fall back to lake build (see {owner_log})")
            yield None
            return
        env.update({SESSION: str(sessions), ROOT: str(cwd), BINARY: str(beam)})
        log(f"leanmr: Lean Beam session ready ({sessions})")
        yield sessions
    finally:
        for key in (SESSION, ROOT, BINARY):
            env.pop(key, None)
        if proc.poll() is None:
            with contextlib.suppress(OSError, subprocess.SubprocessError):
                subprocess.run([*base, "stop"], cwd=cwd, env=env, capture_output=True, timeout=STOP_SECONDS)
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGTERM)
            try:
                proc.wait(timeout=STOP_SECONDS)
            except subprocess.TimeoutExpired:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
