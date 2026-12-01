"""Add a round's new theorems to LeanMR's lemma store after the agent exits (TAUCETI_LEANMR=1).

Reads the built `.olean` files of the modules the round changed against its verification base,
without importing them, and records each theorem's normalized statement with the round as
provenance. Theorems the agent wrote and later dropped are only kept if the build still has them.
"""

from __future__ import annotations

import os
import pwd
import subprocess
import sys
from pathlib import Path

from .leanmr_beam import enabled

TIMEOUT_SECONDS = 300.0


def leanmr_src() -> Path:
    return Path(os.environ.get("LEANMR_SRC") or Path(pwd.getpwuid(os.getuid()).pw_dir) / "repos/misc/leanmr/src")


def harvest_round(cwd: Path, env: dict, logdir: Path, label: str, log=print) -> None:
    """Never raises: a harvest problem is logged and the round goes on."""
    if not enabled(env):
        return
    try:
        from .verification_scope import scope

        base = env.get("TAUCETI_VERIFY_BASE")
        modules = scope(cwd, base, "ordinary")["modules"] if base else []
        if not modules:
            return
        src = leanmr_src()
        if not (src / "leanmr" / "lemma_store.py").is_file():
            log(f"leanmr: lemma store harvest skipped: no LeanMR at {src}")
            return
        command = [
            sys.executable, "-c", "import sys; from leanmr.lemma_store import main; sys.exit(main(sys.argv[1:]))",
            "harvest", "--checkout", str(cwd), "--label", label, "--modules", *modules,
        ]
        run_env = {**env, "PYTHONPATH": f"{src}{os.pathsep}{env.get('PYTHONPATH', '')}".rstrip(os.pathsep)}
        proc = subprocess.run(command, cwd=cwd, env=run_env, capture_output=True, text=True, timeout=TIMEOUT_SECONDS)
        (logdir / "leanmr-harvest.log").open("a").write(proc.stdout + proc.stderr)
        summary = (proc.stdout.strip().splitlines() or [proc.stderr.strip()[-200:]])[0]
        log(f"leanmr: lemma store harvest (exit {proc.returncode}): {summary}")
    except Exception as error:  # noqa: BLE001 - the harvest must not fail the round
        log(f"leanmr: lemma store harvest failed: {error}")
