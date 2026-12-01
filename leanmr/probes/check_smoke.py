"""End-to-end check of the round's Beam session and `leanmr-check`, through the worker's own code.

Usage: python -m leanmr.probes.check_smoke [--worker worker1] FILE.lean
Opens the shared-Mathlib view and a `leanmr_beam.session` the way `run_agent_host` does, then runs
`scripts/leanmr-check` on the file as is, with a failing example appended, and restored.
"""

import argparse
import os
import subprocess
import sys
from pathlib import Path

from leanmr.inview import agent_env
from tauceti_worker import agents, leanmr_beam, shared_mathlib
from tauceti_worker.paths import HERE, user_data_root

BAD = "\nexample : (2 : ℕ) + 2 = 5 := by norm_num\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--worker", default="worker1")
    ap.add_argument("file")
    args = ap.parse_args()
    checkout = user_data_root() / "checkouts" / args.worker / "TauCeti"
    env = agent_env(args.worker)
    env[leanmr_beam.ENABLE] = "1"
    logdir = user_data_root() / "logs" / f"leanmr-{args.worker}"
    logdir.mkdir(parents=True, exist_ok=True)
    target = checkout / args.file
    original = target.read_bytes()
    check = [sys.executable, str(HERE / "scripts" / "leanmr-check"), args.file]
    results = []
    sessions_started = []
    with shared_mathlib.view(checkout, env, logdir, agents._cache_fetch) as prefix:
        # Two rounds in a row: the second session must start after the first one's shutdown.
        for _ in range(2):
            with leanmr_beam.session(checkout, env, prefix, logdir) as sessions:
                print(f"session: {sessions}", flush=True)
                sessions_started.append(sessions is not None)
                try:
                    for label, content in (("as is", original), ("bad edit", original + BAD.encode()), ("restored", original)):
                        target.write_bytes(content)
                        proc = subprocess.run(
                            [*prefix, *check], cwd=checkout, env=env, capture_output=True, text=True,
                            pass_fds=shared_mathlib.lease_fds(env),
                        )
                        print(f"== {label}: exit {proc.returncode}\n{proc.stdout}{proc.stderr}", flush=True)
                        results.append(proc.returncode)
                finally:
                    target.write_bytes(original)
    expected = [0, 1, 0] * 2
    if sessions_started != [True, True]:
        print(f"FAIL: sessions started {sessions_started}")
        return 1
    print("PASS" if results == expected else f"FAIL: exits {results}, expected {expected}")
    return 0 if results == expected else 1


if __name__ == "__main__":
    sys.exit(main())
