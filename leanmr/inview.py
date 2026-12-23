"""Run a command inside a worker's shared-Mathlib view, with the agent's Lean environment.

Usage: python -m leanmr.inview [--worker worker1] [--timestamps] -- CMD...
"""

import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

from tauceti_worker import agents, shared_mathlib
from tauceti_worker.paths import HERE, user_data_root

# The shared-Mathlib build key hashes $LEAN, so a fork at another path would publish its own
# full Mathlib entry. Reuse the installed worker's wrapper path to share its entry.
INSTALLED_LEAN = next(
    (Path.home() / ".local/share/uv/tools/tauceti/lib").glob(
        "python3.*/site-packages/tauceti_worker/scripts/tauceti-lean"
    ),
    HERE / "scripts" / "tauceti-lean",
)


def agent_env(worker: str) -> dict:
    root = user_data_root()
    home = root / "state" / worker / "home"
    env = os.environ.copy()
    env.update(
        HOME=str(home),
        TAUCETI_DATA_HOME=str(home),
        TAUCETI_WORKER_ID=worker,
        LAKE_CACHE_DIR=str(home / ".cache" / "lake"),
        MATHLIB_CACHE_DIR=str(home / ".cache" / "mathlib"),
        ELAN_HOME=str(Path.home() / ".elan"),
        LAKE_ARTIFACT_CACHE="1",
        LAKE_RESTORE_ARTIFACTS="1",
        LAKE_OVERRIDE_LEAN="true",
        LEAN=str(INSTALLED_LEAN),
        LEAN_NUM_THREADS="4",
        RAYON_NUM_THREADS="1",
        TAUCETI_VERIFY_PYTHON=sys.executable,
        TAUCETI_VERIFY_STATE=str(root / "state" / worker),
        PATH=f"{HERE / 'scripts'}:{env.get('PATH', '')}",
    )
    env.pop("LEAN_SYSROOT", None)
    return env


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--worker", default="worker1")
    ap.add_argument("--timestamps", action="store_true", help="prefix each output line with seconds since start")
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    args = ap.parse_args()
    cmd = args.cmd[1:] if args.cmd[:1] == ["--"] else args.cmd
    checkout = user_data_root() / "checkouts" / args.worker / "TauCeti"
    env = agent_env(args.worker)
    logdir = user_data_root() / "logs" / f"leanmr-{args.worker}"
    logdir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    with shared_mathlib.view(checkout, env, logdir, agents._cache_fetch) as prefix:
        print(f"[inview] view ready in {time.monotonic() - t0:.1f}s", file=sys.stderr, flush=True)
        t0 = time.monotonic()
        proc = subprocess.Popen(
            [*prefix, *cmd],
            cwd=checkout,
            env=env,
            pass_fds=shared_mathlib.lease_fds(env),
            stdout=subprocess.PIPE if args.timestamps else None,
            stderr=subprocess.STDOUT if args.timestamps else None,
            text=True,
        )
        if args.timestamps:
            for line in proc.stdout:
                print(f"{time.monotonic() - t0:8.1f} {line}", end="", flush=True)
        rc = proc.wait()
        print(f"[inview] exit={rc} in {time.monotonic() - t0:.1f}s", file=sys.stderr, flush=True)
        return rc


if __name__ == "__main__":
    sys.exit(main())
