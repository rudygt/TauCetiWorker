#!/usr/bin/env python3
"""git-safe-push in a LeanMR round pushes only the files leanmr-verify passed on.

Real git repositories; leanmr-verify runs with a stub in place of the check itself.
"""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


class PushGate(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="test-push-gate-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.verified = self.tmp / "verified"
        for directory in ("scripts", "leanmr", "tauceti_worker"):
            (self.tmp / "tree" / directory).mkdir(parents=True)
        shutil.copy(REPO / "scripts/leanmr-verify", self.tmp / "tree/scripts")
        shutil.copy(REPO / "tauceti_worker/verification_resources.py", self.tmp / "tree/tauceti_worker")
        (self.tmp / "tree/leanmr/fast_verify.py").write_text(
            "import os, subprocess, sys\n"
            "assert os.environ['LEANMR_LAKE'] == 'real'\n"
            "subprocess.run(os.environ.get('MEANWHILE', 'true'), shell=True, check=True)\n"
            "open(os.environ['TAUCETI_VERIFY_STATE'] + '/runs', 'a').write('x')\n"
            "print('scope: scoped')\n"
            "code = int(os.environ.get('CODE', '0'))\n"
            "print('leanmr-verify: ' + ('FAIL' if code else 'PASS in 9.0s; 1 changed module(s)'))\n"
            "sys.exit(code)\n"
        )
        self.work = self.tmp / "work"
        subprocess.run(["git", "init", "-q", "--bare", str(self.tmp / "origin")], check=True)
        subprocess.run(["git", "init", "-q", "-b", "topic", str(self.work)], check=True)
        self.git("remote", "add", "origin", str(self.tmp / "origin"))
        (self.work / "TauCeti").mkdir()
        self.write("A", "one")
        self.git("add", ".")
        self.commit()
        self.git("push", "-q", "origin", "topic")
        self.head = self.git("rev-parse", "HEAD")

    def git(self, *args):
        config = ["-c", "user.name=t", "-c", "user.email=t@example.invalid"]
        done = subprocess.run(["git", *config, *args], cwd=self.work, check=True, capture_output=True, text=True)
        return done.stdout.strip()

    def commit(self, *args):
        self.git("commit", "-q", "-m", "x", *args)

    def write(self, name, text):
        (self.work / "TauCeti" / f"{name}.lean").write_text(text + "\n")

    def verify(self, *args, **env):
        command = [
            sys.executable,
            str(self.tmp / "tree/scripts/leanmr-verify"),
            *(args or ("verify", "--policy", "ordinary")),
        ]
        environ = {**os.environ, "LEANMR_VERIFIED": str(self.verified), "TAUCETI_VERIFY_STATE": str(self.tmp), **env}
        return subprocess.run(command, cwd=self.work, env=environ, capture_output=True, text=True)

    def push(self, gate=True, expect=None):
        environ = {
            **os.environ,
            "TAUCETI_PUSH_REF": "topic",
            "TAUCETI_PUSH_EXPECT": self.head if expect is None else expect,
        }
        for key in ("TAUCETI_CLAIM_KEY", "TAUCETI_PUSH_SERVICE", "TAUCETI_PUSH_REMOTE", "LEANMR_VERIFIED"):
            environ.pop(key, None)
        if gate:
            environ["LEANMR_VERIFIED"] = str(self.verified)
        done = subprocess.run(
            [REPO / "scripts/git-safe-push"], cwd=self.work, env=environ, capture_output=True, text=True
        )
        pushed = subprocess.run(["git", "rev-parse", "topic"], cwd=self.tmp / "origin", capture_output=True, text=True)
        same = pushed.stdout.strip() == self.git("rev-parse", "HEAD")
        self.assertEqual(same, done.returncode == 0, done.stderr)
        return done

    def refused(self, done):
        self.assertEqual(done.returncode, 80, done.stderr)
        self.assertIn("leanmr-verify has not passed", done.stderr)

    def test_what_passed_is_pushed_whether_committed_before_or_after(self):
        self.write("A", "two")
        self.write("New", "new")  # not even added yet
        index = (self.work / ".git/index").read_bytes()
        run = self.verify()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual((self.work / ".git/index").read_bytes(), index)
        self.git("add", ".")
        self.commit()
        self.assertEqual(self.push().returncode, 0)

    def test_the_same_files_are_not_verified_twice(self):
        runs = lambda: len((self.tmp / "runs").read_text())  # noqa: E731
        self.git("fetch", "-q", "origin", "topic:refs/remotes/origin/main")
        self.write("A", "two")
        self.verify(CODE="1")
        self.verify()
        self.assertEqual(runs(), 2)  # a failure is no pass
        self.commit("-a")  # the same files, now committed
        again = self.verify()
        self.assertEqual((again.returncode, runs()), (0, 2), again.stderr)
        self.assertIn("leanmr-verify: PASS in 9.0s", again.stdout)
        self.assertIn("nothing ran again", again.stdout)
        self.assertIn("scope: scoped", Path(again.stdout.split("full output: ")[1].strip()).read_text())
        self.assertEqual(self.push().returncode, 0)
        self.verify(LEANMR_VERIFY_REUSE="0")
        self.assertEqual(runs(), 3)
        self.verify("verify", "--policy", "bump")
        self.assertEqual(runs(), 4)
        self.verify("style")
        self.assertEqual(runs(), 5)
        self.write("A", "three")
        self.verify()
        self.assertEqual(runs(), 6)
        self.git("checkout", "-q", "--", ".")
        self.assertEqual(self.verify().returncode, 0)  # back to what passed
        self.assertEqual(runs(), 6)
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")  # the changes are now others than before
        self.verify()
        self.assertEqual(runs(), 7)

    def test_an_uncommitted_merge_is_not_verified(self):
        runs = lambda: len((self.tmp / "runs").read_text()) if (self.tmp / "runs").exists() else 0  # noqa: E731
        self.git("checkout", "-q", "-b", "other")
        self.write("B", "theirs")
        self.git("add", ".")
        self.commit()
        self.git("checkout", "-q", "topic")
        self.write("A", "two")
        self.commit("-a")
        self.git("merge", "-q", "--no-commit", "--no-ff", "other")
        done = self.verify()
        self.assertEqual((done.returncode, runs()), (1, 0), done.stderr)
        self.assertIn("the merge is not committed yet", done.stdout)
        self.refused(self.push())
        self.verify("style")  # one phase, as asked for
        self.assertEqual(runs(), 1)
        self.git("commit", "-q", "--no-edit")
        self.assertEqual(self.verify().returncode, 0)
        self.assertEqual(runs(), 2)
        self.assertEqual(self.push().returncode, 0)

    def test_a_pass_whose_files_changed_meanwhile_is_not_reused(self):
        self.git("fetch", "-q", "origin", "topic:refs/remotes/origin/main")
        self.write("A", "two")
        self.verify(MEANWHILE="echo three > TauCeti/A.lean")
        self.verify()
        self.write("A", "two")
        self.verify()
        self.assertEqual(len((self.tmp / "runs").read_text()), 3)

    def test_other_files_are_refused(self):
        self.write("A", "two")
        self.commit("-a")
        self.refused(self.push())  # never verified
        self.verify(CODE="1")
        self.refused(self.push())  # failed
        self.verify("style")
        self.refused(self.push())  # one phase
        self.verify("verify", "--modules", "TauCeti.A")
        self.refused(self.push())  # some modules
        run = self.verify(MEANWHILE="echo three > TauCeti/A.lean")
        self.assertIn("files changed while it ran", run.stdout)
        self.refused(self.push())
        self.git("checkout", "-q", "--", ".")
        self.write("Extra", "imported, but never committed")
        self.verify()
        self.refused(self.push())
        (self.work / "TauCeti/Extra.lean").unlink()
        self.verify()
        self.write("A", "four")
        self.commit("-a")
        self.refused(self.push())  # edited after the pass
        self.assertEqual(self.push(gate=False).returncode, 0)

    def test_an_empty_commit_needs_no_verification_but_a_new_branch_does(self):
        self.commit("--allow-empty")
        self.refused(self.push(expect=""))
        self.assertEqual(self.push().returncode, 0)


if __name__ == "__main__":
    unittest.main()
