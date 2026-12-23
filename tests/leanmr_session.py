#!/usr/bin/env python3
"""The round's LeanMR daemon and its agent share one mount of the shared-Mathlib view.

Both used to run under the view prefix, so each mounted the same overlay upper and work directory.
The kernel calls that undefined behaviour ("upperdir is in-use as upperdir/workdir of another
mount"), and in practice the agent's later mount broke the daemon's copy-ups: every Lake build the
daemon ran to restore imports failed with "failed to cache artifact". Pinned here, against a real
bwrap overlay and a stub daemon:

  1. The agent runs in the daemon's mount namespace, and each sees what the other writes.
  2. A daemon that never answers is gone before the agent mounts the view itself.
  3. A daemon that exits mid-round hands later launches back to the view, without its session.
  4. The lemma index is brought up to date in the daemon's mount before the agent starts, and an
     index that hangs is killed with everything it started.
"""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tauceti_worker import leanmr_session
from tauceti_worker.shared_mathlib import capability, view_command

STUB_DAEMON = r"""
import json, os, socket, sys, time
from pathlib import Path
args = sys.argv[1:]
if args[0] == "remote":
    root = Path(args[args.index("--root") + 1])
    (root / "remote-setup.json").write_text(json.dumps({"argv": args, "target": os.environ.get("LEANBOOST_REMOTE")}))
    sys.exit(int(os.environ.get("STUB_REMOTE_EXIT", "0")))
sessions, root = Path(args[args.index("--session-dir") + 1]), Path(args[args.index("--root") + 1])
if args[0] == "check":
    files = [a for a in args if a.endswith(".lean")]
    print("check", *(os.path.relpath(f, root) for f in files), flush=True)
    sys.exit(any("Bad" in f for f in files))
(root / "pid").write_text(str(os.getpid()))
(root / "daemon-env.json").write_text(
    json.dumps({k: v for k, v in os.environ.items() if "LEANBOOST" in k})
)
(root / "target/from-daemon").write_text("daemon\n")
if os.environ.get("STUB_SILENT") == "1":
    time.sleep(600)
server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
server.bind(str(sessions / "session.sock"))
server.listen()
while True:
    conn, _ = server.accept()
    with conn:
        request = json.loads(conn.makefile("rb").readline())
        op = request["op"]
        if op == "build":
            (root / "build.json").write_text(json.dumps(request))
        reply = {"ok": True, "mnt": os.readlink("/proc/self/ns/mnt"),
                 "seen": sorted(os.listdir(root / "target"))}
        conn.sendall(json.dumps(reply).encode() + b"\n")
    if op == "quit":
        sys.exit(0)
"""

STUB_LEMMAS = r"""
import json, os, subprocess, sys, time
from pathlib import Path
args = sys.argv[1:]
root = Path(args[args.index("--checkout") + 1])
mode = os.environ.get("STUB_INDEX", "ok")
(root / "indexed").write_text(json.dumps({"argv": args, "mnt": os.readlink("/proc/self/ns/mnt")}))
if mode == "hang":
    (root / "index-child").write_text(str(subprocess.Popen(["sleep", "600"]).pid))
    time.sleep(600)
if mode == "fail":
    sys.exit(1)
print(json.dumps({"built": 3, "scanned": 1, "theorems": 42}))
"""


def gone(pid, seconds=10.0):
    deadline = time.monotonic() + seconds
    while not leanmr_session._exited(pid):
        if time.monotonic() >= deadline:
            return False
        time.sleep(0.05)
    return True


class SessionSocketPath(unittest.TestCase):
    """The worker must look for the daemon where the installed leanboost listens. It moves the socket of a
    session directory with a long path; the worker did not, and every round lost its session."""

    def test_leanboost_listens_in_every_session_directory_the_worker_makes(self):
        try:
            from leanboost.session import daemon_socket
        except ImportError:
            self.skipTest("leanboost needed: the worker's dependency")
        base = Path(tempfile.mkdtemp(prefix="t-", dir="/tmp"))
        self.addCleanup(shutil.rmtree, base, True)
        short = moved = 0
        for pad in range(1, 60):
            state = base / ("s" * pad)
            state.mkdir()
            sessions = leanmr_session._fresh_session_dir(state)
            self.addCleanup(shutil.rmtree, sessions, True)
            self.assertEqual(daemon_socket(sessions), sessions / leanmr_session.SOCKET)
            if state in sessions.parents:
                short += 1
            else:
                moved += 1
        self.assertTrue(short and moved, (short, moved))  # both sides of the limit were tried


class LeanMRSessionMount(unittest.TestCase):
    def setUp(self):
        ok, reason = capability()
        if not ok:
            self.skipTest(reason)
        self.root = Path(tempfile.mkdtemp(prefix="test-leanmr-session-"))
        self.addCleanup(self._cleanup)
        for name in ("lower", "upper", "work", "target", "pool", "logs", "state", "src/leanboost"):
            (self.root / name).mkdir(parents=True)
        (self.root / "lower/base").write_text("base\n")
        (self.root / "src/leanboost/__init__.py").write_text("")
        (self.root / "src/leanboost/session.py").write_text(STUB_DAEMON)
        (self.root / "src/leanboost/lemmas.py").write_text(STUB_LEMMAS)
        self.view = view_command(
            [(self.root / "lower", self.root / "upper", self.root / "work", self.root / "target")],
            self.root / "pool",
        )
        self.env = {
            **os.environ,
            "TAUCETI_LEANMR": "1",
            "LEANBOOST_SRC": str(self.root / "src"),
            "TAUCETI_VERIFY_STATE": str(self.root / "state"),
        }
        self.logs = []

    def _cleanup(self):
        # OverlayFS leaves its work directory unreadable to the owner.
        for path in self.root.rglob("*"):
            if path.is_dir() and not path.is_symlink():
                path.chmod(0o700)
        shutil.rmtree(self.root, ignore_errors=True)

    def session(self):
        return leanmr_session.session(self.root, self.env, self.view, self.root / "logs", log=self.logs.append)

    def agent(self, prefix, script):
        return subprocess.run(
            [*prefix, "sh", "-c", script], cwd=self.root, env=self.env, capture_output=True, text=True, timeout=30
        )

    def ask(self, op):
        return leanmr_session._request(Path(self.env[leanmr_session.SESSION]), {"op": op}, 5.0)

    def test_the_agent_joins_the_daemons_mount_instead_of_mounting_the_view_again(self):
        with self.session() as agent_prefix:
            run = self.agent(
                agent_prefix(),
                "readlink /proc/self/ns/mnt; cat target/base target/from-daemon; echo agent > target/from-agent",
            )
            self.assertEqual(run.returncode, 0, run.stderr)
            mnt, *seen = run.stdout.split()
            daemon = self.ask("ping")
            self.assertEqual(mnt, daemon["mnt"])
            self.assertEqual(seen, ["base", "daemon"])
            self.assertIn("from-agent", daemon["seen"])
            pid = int((self.root / "pid").read_text())
        self.assertEqual(sorted(os.listdir(self.root / "upper")), ["from-agent", "from-daemon"])
        self.assertEqual(os.listdir(self.root / "target"), [])
        self.assertTrue(gone(pid))
        self.assertNotIn(leanmr_session.SESSION, self.env)

    def test_a_daemon_that_never_answers_is_gone_before_the_agent_mounts_the_view(self):
        self.env["STUB_SILENT"] = "1"
        with patch.object(leanmr_session, "READY_SECONDS", 2.0), self.session() as agent_prefix:
            self.assertEqual(agent_prefix(), self.view)
            self.assertTrue(gone(int((self.root / "pid").read_text()), seconds=0.0))
            self.assertNotIn(leanmr_session.SESSION, self.env)
        self.assertTrue(any("did not start" in line for line in self.logs))

    def test_a_daemon_that_exits_hands_later_launches_back_to_the_view(self):
        with self.session() as agent_prefix:
            self.assertNotEqual(agent_prefix(), self.view)
            self.ask("quit")
            pid = int((self.root / "pid").read_text())
            self.assertTrue(gone(pid))
            self.assertEqual(agent_prefix(), self.view)
            self.assertNotIn(leanmr_session.SESSION, self.env)
            run = self.agent(agent_prefix(), "cat target/from-daemon")
            self.assertEqual((run.returncode, run.stdout), (0, "daemon\n"), run.stderr)
        self.assertTrue(any("session exited" in line for line in self.logs))

    def test_the_lemma_index_is_updated_in_the_daemons_mount_before_the_agent_starts(self):
        with self.session() as agent_prefix:
            indexed = json.loads((self.root / "indexed").read_text())
            self.assertEqual(indexed["mnt"], self.ask("ping")["mnt"])
            self.assertEqual(indexed["argv"][:3], ["index", "--checkout", str(self.root)])
            self.assertNotEqual(agent_prefix(), self.view)
        self.assertTrue(any("lemma index up to date" in line and "42 theorems" in line for line in self.logs))

    def test_a_failed_index_is_logged_and_the_round_goes_on(self):
        self.env["STUB_INDEX"] = "fail"
        with self.session() as agent_prefix:
            self.assertNotEqual(agent_prefix(), self.view)
        self.assertTrue(any("lemma index not updated (exit 1" in line for line in self.logs))

    def test_an_index_that_hangs_is_killed_with_everything_it_started(self):
        self.env["STUB_INDEX"] = "hang"
        with patch.object(leanmr_session, "INDEX_SECONDS", 2.0), self.session() as agent_prefix:
            self.assertNotEqual(agent_prefix(), self.view)
            child = int((self.root / "index-child").read_text())
            self.assertTrue(gone(child, seconds=5.0))
        self.assertTrue(any("not updated within 2s" in line for line in self.logs))
        self.assertIn("timed out after 2s", (self.root / "logs/leanboost-index.log").read_text())

    def test_index_timeout_env_override_controls_the_cap(self):
        self.env["STUB_INDEX"] = "hang"
        self.env["TAUCETI_LEANMR_INDEX_TIMEOUT"] = "1.5"
        with self.session() as agent_prefix:
            self.assertNotEqual(agent_prefix(), self.view)
            child = int((self.root / "index-child").read_text())
            self.assertTrue(gone(child, seconds=5.0))
        self.assertTrue(any("not updated within 2s" in line for line in self.logs))

    def test_missing_native_mathlib_background_build_waits_until_lemma_index_finishes(self):
        self.env["TAUCETI_SHARED_MATHLIB_KEY"] = "b" * 64
        order = []

        def fake_start_background(key, layout, env):
            self.assertTrue((self.root / "indexed").is_file(), "background build started before lemma index finished")
            order.append(("native-bg", key))

        with (
            patch.object(leanmr_session.native_mathlib, "disabled", return_value=None),
            patch.object(leanmr_session.native_mathlib, "preload", return_value=None),
            patch.object(leanmr_session.native_mathlib, "state", return_value="missing"),
            patch.object(leanmr_session.native_mathlib, "start_background", side_effect=fake_start_background),
            self.session() as agent_prefix,
        ):
            self.assertNotEqual(agent_prefix(), self.view)
        self.assertEqual(order, [("native-bg", "b" * 64)])
        self.assertEqual(sum("being built in the background" in line for line in self.logs), 1)
        daemon_env = json.loads((self.root / "daemon-env.json").read_text())
        self.assertNotIn("LEANBOOST_NATIVE_PRELOAD", daemon_env)

    def test_already_built_native_mathlib_still_preloads_the_daemon(self):
        self.env["TAUCETI_SHARED_MATHLIB_KEY"] = "c" * 64
        with (
            patch.object(leanmr_session.native_mathlib, "disabled", return_value=None),
            patch.object(leanmr_session.native_mathlib, "preload", return_value="/fake/libMathlib.so"),
            patch.object(leanmr_session.native_mathlib, "start_background") as start_bg,
            self.session() as agent_prefix,
        ):
            self.assertNotEqual(agent_prefix(), self.view)
        start_bg.assert_not_called()
        daemon_env = json.loads((self.root / "daemon-env.json").read_text())
        self.assertEqual(daemon_env.get("LEANBOOST_NATIVE_PRELOAD"), "/fake/libMathlib.so")
        self.assertTrue(any("native Mathlib loaded" in line for line in self.logs))

    def test_remote_env_reaches_daemon_only_is_scrubbed_from_agent_and_skips_local_native(self):
        self.env.update(
            {
                "TAUCETI_LEANBOOST_REMOTE": "worker@example.invalid",
                "TAUCETI_LEANBOOST_REMOTE_SSH": "ssh -i /nonexistent/key",
                "TAUCETI_LEANBOOST_REMOTE_BACKEND": "firecracker",
                "TAUCETI_LEANBOOST_REMOTE_ARTIFACTS": "https://cache.example.invalid/artifacts",
                "TAUCETI_SHARED_MATHLIB_KEY": "a" * 64,
            }
        )
        with patch.object(leanmr_session, "native", side_effect=AssertionError("local native must be skipped")):
            with self.session() as agent_prefix:
                daemon_env = json.loads((self.root / "daemon-env.json").read_text())
                self.assertEqual(daemon_env.get("LEANBOOST_ENGINE"), "remote")
                self.assertEqual(daemon_env.get("LEANBOOST_REMOTE"), "worker@example.invalid")
                self.assertEqual(daemon_env.get("LEANBOOST_REMOTE_SSH"), "ssh -i /nonexistent/key")
                self.assertEqual(daemon_env.get("LEANBOOST_REMOTE_BACKEND"), "firecracker")
                self.assertEqual(
                    daemon_env.get("LEANBOOST_REMOTE_ARTIFACTS"), "https://cache.example.invalid/artifacts"
                )
                setup = json.loads((self.root / "remote-setup.json").read_text())
                self.assertEqual(setup["argv"][:2], ["remote", "setup"])
                self.assertEqual(setup["target"], "worker@example.invalid")
                for key in leanmr_session.REMOTE_ENV_KEYS:
                    self.assertNotIn(key, self.env)
                self.assertEqual(self.env.get(leanmr_session.NO_START), "1")
                run = self.agent(
                    agent_prefix(),
                    'python3 -c \'import os, json; print(json.dumps({k: v for k, v in os.environ.items() if "REMOTE" in k or k in ("LEANBOOST_ENGINE", "LEANBOOST_SESSION_NO_START")}))\'',
                )
                self.assertEqual(run.returncode, 0, run.stderr)
                agent_remote = json.loads(run.stdout)
                for key in leanmr_session.REMOTE_ENV_KEYS:
                    self.assertNotIn(key, agent_remote)
                self.assertEqual(agent_remote.get("LEANBOOST_SESSION_NO_START"), "1")
        self.assertNotIn(leanmr_session.NO_START, self.env)
        self.assertTrue(any("remote=worker@example.invalid" in line for line in self.logs))

    def test_the_remote_server_gets_ready_for_the_round_meanwhile(self):
        self.env["TAUCETI_LEANBOOST_REMOTE"] = "worker@example.invalid"
        with patch.object(leanmr_session, "_unchanged_imports", return_value=("c" * 40, ["TauCeti.A", "TauCeti.B.C"])):
            with self.session():
                deadline = time.monotonic() + 10
                while not any("ready for this round" in line for line in self.logs):
                    self.assertLess(time.monotonic(), deadline, self.logs)
                    time.sleep(0.05)
        request = json.loads((self.root / "build.json").read_text())
        self.assertEqual((request["base"], request["targets"]), ("c" * 40, ["+TauCeti.A", "+TauCeti.B.C"]))

    def test_a_round_without_a_remote_server_prepares_none(self):
        with patch.object(leanmr_session, "_prepare_remote", side_effect=AssertionError("there is no server")):
            with self.session() as agent_prefix:
                self.assertNotEqual(agent_prefix(), self.view)
        self.assertFalse((self.root / "build.json").exists())

    def test_the_agents_lake_build_is_a_check_and_the_rest_is_the_real_lake(self):
        real = self.root / "real"
        real.mkdir()
        (real / "lake").write_text('#!/bin/sh\necho "real $*"\n')
        (real / "lake").chmod(0o755)
        (self.root / "T").mkdir()
        for name in ("A", "B", "Bad"):
            (self.root / f"T/{name}.lean").write_text("")
        # The worker's own wrapper runs the next `lake` on the PATH: the round's must not be that one again.
        wrapper = Path(__file__).resolve().parents[1] / "scripts"
        self.assertTrue((wrapper / "lake").is_file())
        for key in ("TAUCETI_SHARED_MATHLIB_VIEW", "TAUCETI_PR_CACHE_INSTALLED"):
            self.env.pop(key, None)
        path = self.env["PATH"] = os.pathsep.join([str(wrapper), str(real), self.env["PATH"]])
        done = "lake build: checked {} module(s) with leanmr-check, {}; nothing was built. " + (
            "leanmr-verify runs the real build after your last edit."
        )
        cases = [
            ("lake build T.A 2>&1", ["check T/A.lean", done.format(1, "no errors")]),
            ("lake build --iofail +T.A T/B.lean T.A", ["check T/A.lean T/B.lean", done.format(2, "no errors")]),
            ("lake build T.Bad || echo failed", ["check T/Bad.lean", done.format(1, "with errors"), "failed"]),
            ("LEANMR_LAKE=real lake build T.A", ["real build T.A"]),
            ("lake build", ["real build"]),
            ("lake build T", ["real build T"]),
            ("lake build T.A T.Gone", ["real build T.A T.Gone"]),
            ("lake build T.A:olean", ["real build T.A:olean"]),
            ("lake build -d x T.A", ["real build -d x T.A"]),
            ("cd T && lake build T.A", ["real build T.A"]),
            ("lake env printenv", ["real env printenv"]),
            ("lake --version", ["real --version"]),
            ("lake", ["real "]),
        ]
        with patch.object(leanmr_session, "native", return_value=None):
            with patch.object(leanmr_session, "_start_native_background"), self.session() as agent_prefix:
                daemon_path = Path(f"/proc/{int((self.root / 'pid').read_text())}/environ").read_bytes().split(b"\0")
                self.assertIn(f"PATH={path}".encode(), daemon_path)  # its import builds need the real one
                for script, lines in cases:
                    run = self.agent(agent_prefix(), script)
                    self.assertEqual(run.stdout.splitlines(), lines, (script, run.stderr))
        self.assertEqual(self.env["PATH"], path)

    def test_each_round_starts_with_nothing_verified_unless_the_gate_is_off(self):
        verified = self.root / "state/leanmr-verified"
        verified.write_text("from another round\n")
        with patch.object(leanmr_session, "native", return_value=None):
            with patch.object(leanmr_session, "_start_native_background"), self.session():
                self.assertEqual(self.env[leanmr_session.VERIFIED], str(verified))
                self.assertFalse(verified.exists())
            self.assertNotIn(leanmr_session.VERIFIED, self.env)
            self.env["LEANMR_PUSH_GATE"] = "0"
            with patch.object(leanmr_session, "_start_native_background"), self.session():
                self.assertNotIn(leanmr_session.VERIFIED, self.env)

    def test_a_round_runs_lean_here_when_the_remote_is_not_usable(self):
        self.env.update({"TAUCETI_LEANBOOST_REMOTE": "worker@example.invalid", "STUB_REMOTE_EXIT": "1"})
        with patch.object(leanmr_session, "native", return_value=None) as native:
            with patch.object(leanmr_session, "_start_native_background"), self.session():
                native.assert_called_once()
                daemon_env = json.loads((self.root / "daemon-env.json").read_text())
                for key in ("LEANBOOST_ENGINE", "LEANBOOST_REMOTE"):
                    self.assertNotIn(key, daemon_env)
                self.assertEqual(self.env.get(leanmr_session.NO_START), "1")
        self.assertTrue(any("is not usable (exit 1" in line for line in self.logs), self.logs)

    def test_remote_env_is_scrubbed_even_when_leanmr_is_disabled(self):
        self.env["TAUCETI_LEANMR"] = "0"
        self.env["TAUCETI_LEANBOOST_REMOTE"] = "worker@example.invalid"
        self.env["TAUCETI_LEANBOOST_REMOTE_SSH"] = "ssh -i /nonexistent/key"
        with self.session() as agent_prefix:
            self.assertEqual(agent_prefix(), self.view)
            for key in leanmr_session.REMOTE_ENV_KEYS:
                self.assertNotIn(key, self.env)

    def test_saved_leanboost_config_is_ignored_by_daemon_and_agent(self):
        config = self.root / "leanboost-config.toml"
        config.write_text('engine = "remote"\n[remote]\ntarget = "worker@example.invalid"\n')
        self.env[leanmr_session.CONFIG] = str(config)
        with self.session() as agent_prefix:
            daemon_env = json.loads((self.root / "daemon-env.json").read_text())
            self.assertEqual(daemon_env.get(leanmr_session.CONFIG), os.devnull)
            self.assertNotIn("LEANBOOST_ENGINE", daemon_env)
            run = self.agent(agent_prefix(), "python3 -c 'import os; print(os.environ.get(\"LEANBOOST_CONFIG\"))'")
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), os.devnull)


class UnchangedImports(unittest.TestCase):
    def test_what_the_changed_files_import_but_do_not_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args):
                identity = ["-c", "user.name=t", "-c", "user.email=t@example.invalid"]
                done = subprocess.run(["git", *identity, *args], cwd=root, check=True, capture_output=True, text=True)
                return done.stdout.strip()

            def write(name, text):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)

            git("init", "-q")
            for name in ("A", "B/C", "D", "E"):
                write(f"TauCeti/{name}.lean", "def x := 1\n")
            git("add", "-A")
            git("commit", "-qm", "main")
            base = git("rev-parse", "HEAD")
            git("update-ref", "refs/remotes/origin/main", base)
            self.assertEqual(leanmr_session._unchanged_imports(root), (base, ["TauCeti.A"]))
            write(
                "TauCeti/B/C.lean",
                "module\n\npublic import TauCeti.A\nimport all TauCeti.D\nimport Mathlib.Order.Basic\n"
                "import TauCeti.New\nimport TauCeti.Gone\n",
            )
            write("TauCeti/New.lean", "import TauCeti.B.C\n")
            (root / "TauCeti/E.lean").unlink()
            git("add", "-A")
            git("commit", "-qm", "branch")
            self.assertEqual(leanmr_session._unchanged_imports(root), (base, ["TauCeti.A", "TauCeti.D"]))


if __name__ == "__main__":
    unittest.main()
