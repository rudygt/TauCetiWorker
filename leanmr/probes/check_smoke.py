"""Does everything a round uses from leanboost work here? With a remote server configured, is it used?

Usage: python -m leanmr.probes.check_smoke [--local] [--keep]

Set the worker's TAUCETI_LEANBOOST_REMOTE* variables first; `--local` tests a machine without a remote.
Needs no round and no API. It has a checkout of its own (worker name `smoke`, at the commit the worker's own
checkout has), so it can run next to a working worker, if that has the same leanboost: a server runs one
version, and another one replaces it. The first run takes minutes more, to index the lemmas.

It opens the shared-Mathlib view and the session as a round does and runs what an agent runs on two small
new files, B importing A. A step fails when its exit code or its output is not what it should be, and when
Lean ran here instead of there.
"""

import argparse
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from leanmr.inview import agent_env
from tauceti_worker import agents, leanmr_session, shared_mathlib
from tauceti_worker.paths import HERE, user_data_root

NAME = "smoke"
A, B, C = (f"TauCeti/Order/LeanboostSmoke{x}.lean" for x in "ABC")
HEADER = """/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import {}

/-!
# A small file that tests leanboost
-/

public section

namespace TauCeti

"""
FILE_A = (
    HEADER.format("Mathlib.Order.Lattice")
    + """/-- A number for the smoke test. -/
def leanboostSmoke : ℕ := {}

/-- What the number is. -/
theorem leanboostSmoke_eq : leanboostSmoke = {} := by
  {}

end TauCeti
"""
)
FILE_B = (
    HEADER.format("TauCeti.Order.LeanboostSmokeA")
    + """/-- True only for the edited number. -/
theorem leanboostSmoke_add_one : leanboostSmoke + 1 = 6 := by
  rw [leanboostSmoke_eq]

end TauCeti
"""
)
FILE_C = (
    HEADER.format("TauCeti.Order.LeanboostSmokeA\npublic import Mathlib.Order.Lattice")
    + """/-- True only for the first number. -/
theorem leanboostSmoke_eq_four : leanboostSmoke = 4 :=
  leanboostSmoke_eq

end TauCeti
"""
)


def git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def prepare(worker: str) -> Path:
    """The smoke checkout, clean and at the commit of main that the worker's checkout has, whose Mathlib is here."""
    ours = user_data_root() / "checkouts" / worker / "TauCeti"
    url, commit = git(ours, "remote", "get-url", "origin"), git(ours, "rev-parse", "origin/main")
    checkout = user_data_root() / "checkouts" / NAME / "TauCeti"
    if not (checkout / ".git").is_dir():
        checkout.mkdir(parents=True, exist_ok=True)
        git(checkout, "init", "-q")
        git(checkout, "remote", "add", "origin", url)
        objects = git(ours, "rev-parse", "--path-format=absolute", "--git-path", "objects")
        (checkout / ".git/objects/info/alternates").write_text(objects + "\n")  # the whole history, not copied
    git(checkout, "update-ref", "refs/remotes/origin/main", commit)
    git(checkout, "checkout", "-q", "-f", "-B", "smoke", commit)
    git(checkout, "clean", "-q", "-f", "-d")
    # What the lints learned from the whole library; without it they read all of it again, for minutes.
    home = Path("home/.cache/leanmr/dot-notation")
    for theirs, mine in (
        (ours / ".lake/dot-notation-context", checkout / ".lake/dot-notation-context"),
        (user_data_root() / "state" / worker / home, user_data_root() / "state" / NAME / home),
    ):
        if theirs.is_dir():
            shutil.copytree(theirs, mine, dirs_exist_ok=True)
    return checkout


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--worker", default="worker1", help="whose commit and Mathlib to use")
    ap.add_argument("--local", action="store_true", help="test without a remote server")
    ap.add_argument("--keep", action="store_true", help="print every step's output, not only of failed ones")
    args = ap.parse_args()
    if not args.local and not leanmr_session.remote_env():
        print("no remote server: set TAUCETI_LEANBOOST_REMOTE, or pass --local")
        return 2
    began = time.monotonic()
    checkout = prepare(args.worker)
    env = agent_env(NAME)
    env[leanmr_session.ENABLE] = "1"
    if args.local:
        for key in leanmr_session.REMOTE_ENV_KEYS:
            env.pop(key, None)
    Path(env["TAUCETI_VERIFY_STATE"], "home").mkdir(parents=True, exist_ok=True)
    logdir = user_data_root() / "logs" / f"leanmr-{NAME}"
    logdir.mkdir(parents=True, exist_ok=True)
    there = "" if args.local else r"remote server builds"
    one_build = rf"(?!.*{there}.*{there}).*{there}" if there else ""
    script = lambda name: f"{shlex.quote(sys.executable)} {shlex.quote(str(HERE / 'scripts' / name))}"  # noqa: E731
    check, goals, attempt = script("leanmr-check"), script("leanmr-goals"), script("leanmr-try")
    good, edited = FILE_A.format(4, 4, "rfl"), FILE_A.format(5, 5, "rfl")
    broken, unfinished = FILE_A.format(4, 5, "rfl"), FILE_A.format(4, 4, "sorry")
    verify = f"{script('leanmr-verify')} verify --policy ordinary"
    push = shlex.quote(str(HERE / "scripts" / "git-safe-push"))
    commit = "git add TauCeti && git -c user.name=smoke -c user.email=smoke@example.invalid commit -q -m smoke"
    # What it shows, the files before it (None: as they are), the command, its exit code, what the output has.
    steps = [
        ("a new file is checked", {A: good}, f"{check} {A}", 0, r"0 error\(s\)"),
        ("a wrong proof is an error", {A: broken}, f"{check} {A}", 1, r"SmokeA\.lean:23:\d+: error"),
        ("the goal at a sorry", {A: unfinished}, f"{goals} {A} leanboostSmoke_eq", 0, r"⊢ leanboostSmoke = 4"),
        ("several tactics at once", None, f"{attempt} {A} leanboostSmoke_eq 'exact absurd' 'rfl'", 0, r"\] proved +rfl"),
        ("a theorem found by its statement", {A: good},
         f"{script('leanmr-lookup')} --file {A} '(a : Int) {{b : Int}} (h : 0 < b) : a % b < b'", 0, r"emod_lt_of_pos"),
        ("an importer sees the import before its edit", {B: FILE_B}, f"{check} {B}", 1, r"SmokeB\.lean:\d+:\d+: error"),
        ("an edited import is compiled first" + (", on the server" if there else ""), {A: edited}, f"{check} {B}", 0,
         rf"(?s){there}.*0 error\(s\)"),
        ("files checked together need one build", {A: good, B: FILE_B.replace("= 6", "= 5"), C: FILE_C},
         f"{check} {B} {C}", 0, rf"(?s)\A{one_build}.*SmokeC\.lean: 0 error"),
        ("lake build checks", {A: edited, B: FILE_B, C: None}, "lake build TauCeti.Order.LeanboostSmokeA", 0, r"nothing was built"),
        ("the other lake commands are Lake's", None, "lake --version", 0, r"Lake version"),
        ("a push before the verification is refused", None, f"{commit}; {push} smoke", 80, r"has not passed"),
        ("the full verification passes" + (", built and linted on the server" if there else ""), None, verify, 0,
         rf"(?s){there}.*leanmr-verify: PASS"),
        ("then the push goes through", None, f"{push} smoke", 0, r"create-only"),
    ]  # fmt: skip
    failed = []
    with (
        tempfile.TemporaryDirectory(prefix="leanboost-smoke-") as tmp,
        shared_mathlib.view(checkout, env, logdir, agents._cache_fetch) as prefix,
        leanmr_session.session(checkout, env, prefix, logdir) as agent_prefix,
    ):
        remote = Path(tmp) / "remote.git"
        subprocess.run(["git", "init", "-q", "--bare", str(remote)], check=True)
        shutil.copy(checkout / ".git/objects/info/alternates", remote / "objects/info")  # it has the history already
        for key in [k for k in env if k.startswith(("TAUCETI_PUSH_", "TAUCETI_CLAIM_"))]:
            del env[key]
        env["TAUCETI_PUSH_REMOTE"] = str(remote)
        if agent_prefix() == list(prefix):
            print(f"FAIL: no session; see {logdir}")
            return 1
        ping = leanmr_session._request(Path(env[leanmr_session.SESSION]), {"op": "ping"}, 10.0)
        if (ping.get("engine") == "remote") == args.local:
            print(f"FAIL: Lean runs on the engine {ping.get('engine')!r}; see {logdir}")
            return 1
        print(
            f"ready in {time.monotonic() - began:.0f}s, Lean runs {'here' if args.local else 'on the server'}",
            flush=True,
        )
        for label, files, command, code, pattern in steps:
            for name, text in (files or {}).items():
                if text is None:
                    (checkout / name).unlink()
                else:
                    (checkout / name).write_text(text, encoding="utf-8")
            started = time.monotonic()
            run = subprocess.run(
                [*agent_prefix(), "bash", "-c", command],
                cwd=checkout,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                pass_fds=shared_mathlib.lease_fds(env),
            )
            ok = run.returncode == code and re.search(pattern, run.stdout) is not None
            print(f"{'ok  ' if ok else 'FAIL'} {time.monotonic() - started:6.1f}s  {label}", flush=True)
            if not ok or args.keep:
                print(f"  exit {run.returncode} (wanted {code}, and output with {pattern!r})")
                print("".join(f"  | {line}\n" for line in run.stdout.splitlines()[-40:]), end="", flush=True)
            if not ok:
                failed.append(label)
    print(f"{'FAIL: ' + '; '.join(failed) if failed else 'PASS'} ({time.monotonic() - began:.0f}s)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
