"""End-to-end check of the round's session (leanboost) and the leanmr-* scripts, through the worker's own code.

Usage: python -m leanmr.probes.check_smoke [--worker worker1] FILE.lean TACTIC_LINE
Opens the shared-Mathlib view and a `leanmr_session.session` the way `run_agent_host` does, twice in
a row, and in each runs the scripts an agent would: `leanmr-check` on the file as is, with a failing
example appended, with the tactic at TACTIC_LINE (inside a proof mid-file) replaced by `exact foo`,
then `leanmr-goals` and `leanmr-try` with the original tactic on that line, and the file restored;
then `leanmr-lookup` finds Mathlib's `Finset.card_union_add_card_inter` and Lean's `Int.emod_lt_of_pos` from
their statements. Each runs under the agent's prefix, in the daemon's mount namespace, as in a round.
"""

import argparse
import subprocess
import sys
import time

from leanmr.inview import agent_env
from tauceti_worker import agents, leanmr_session, shared_mathlib
from tauceti_worker.paths import HERE, user_data_root

BAD = "\nexample : (2 : ℕ) + 2 = 5 := by norm_num\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--worker", default="worker1")
    ap.add_argument("file")
    ap.add_argument("line", type=int)
    args = ap.parse_args()
    checkout = user_data_root() / "checkouts" / args.worker / "TauCeti"
    env = agent_env(args.worker)
    env[leanmr_session.ENABLE] = "1"
    logdir = user_data_root() / "logs" / f"leanmr-{args.worker}"
    logdir.mkdir(parents=True, exist_ok=True)
    target = checkout / args.file
    original = target.read_text(encoding="utf-8")
    lines = original.splitlines(keepends=True)
    tactic_line = lines[args.line - 1]
    tactic = tactic_line.strip()
    indent = tactic_line[: len(tactic_line) - len(tactic_line.lstrip())]
    broken = "".join([*lines[: args.line - 1], f"{indent}exact foo\n", *lines[args.line :]])

    def script(name: str, *argv: str) -> list[str]:
        return [sys.executable, str(HERE / "scripts" / name), *argv]

    steps = [
        ("check as is", original, script("leanmr-check", args.file), 0),
        ("check with a failing example at the end", original + BAD, script("leanmr-check", args.file), 1),
        ("check restored", original, script("leanmr-check", args.file), 0),
        (f"check with line {args.line} broken", broken, script("leanmr-check", args.file), 1),
        (f"goals at line {args.line}", broken, script("leanmr-goals", args.file, str(args.line)), 0),
        (f"try `{tactic}` at line {args.line}", broken, script("leanmr-try", args.file, str(args.line), tactic), 0),
        ("check restored", original, script("leanmr-check", args.file), 0),
        (
            "lookup a Mathlib theorem by statement",
            original,
            script(
                "leanmr-lookup",
                "--file",
                args.file,
                "{α : Type*} [DecidableEq α] (s t : Finset α) : (s ∪ t).card + (s ∩ t).card = s.card + t.card",
            ),
            0,
        ),
        (
            "lookup a Lean core theorem by statement",
            original,
            script("leanmr-lookup", "--file", args.file, "(a : Int) {b : Int} (h : 0 < b) : a % b < b"),
            0,
        ),
    ]
    results, expected, sessions_started = [], [], []
    with shared_mathlib.view(checkout, env, logdir, agents._cache_fetch) as prefix:
        # Two rounds in a row: the second session must start after the first one stopped.
        for _ in range(2):
            with leanmr_session.session(checkout, env, prefix, logdir) as agent_prefix:
                joined = agent_prefix() != list(prefix)
                print(f"session: {env.get(leanmr_session.SESSION)} (agent joins its namespace: {joined})", flush=True)
                sessions_started.append(joined)
                try:
                    for label, content, command, want in steps:
                        target.write_text(content, encoding="utf-8")
                        time.sleep(1.0)  # an agent reads each result before its next call
                        started = time.monotonic()
                        proc = subprocess.run(
                            [*agent_prefix(), *command],
                            cwd=checkout,
                            env=env,
                            capture_output=True,
                            text=True,
                            pass_fds=shared_mathlib.lease_fds(env),
                        )
                        elapsed = time.monotonic() - started
                        print(
                            f"== {label}: exit {proc.returncode} in {elapsed:.2f}s\n{proc.stdout}{proc.stderr}",
                            flush=True,
                        )
                        results.append(proc.returncode)
                        expected.append(want)
                finally:
                    target.write_text(original, encoding="utf-8")
    if sessions_started != [True, True]:
        print(f"FAIL: sessions started {sessions_started}")
        return 1
    print("PASS" if results == expected else f"FAIL: exits {results}, expected {expected}")
    return 0 if results == expected else 1


if __name__ == "__main__":
    sys.exit(main())
