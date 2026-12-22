#!/usr/bin/env python3
"""scripts/leanmr-try over leanboost's `try` and `try_many`: one tactic keeps its old request and
output; several go to `try_many` in one request and print one line per tactic. The daemon is a
scripted stand-in on the session socket; leanboost's own client code runs unchanged."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import importlib.util
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEANBOOST_SRC = os.environ.get("LEANBOOST_SRC")
HAS_LEANBOOST = (
    (Path(LEANBOOST_SRC) / "leanboost" / "session.py").is_file()
    if LEANBOOST_SRC
    else importlib.util.find_spec("leanboost") is not None
)

GOALS = ["case left\na b : Nat\nh : a = b\n⊢ b = a", "case right\na b : Nat\nh : a = b\n⊢ a + 0 = b"]


def answer(req: dict) -> dict:
    """What the session daemon answers for the test file."""
    if req["op"] == "try":
        if req["tactic"] == "rfl":
            return {"ok": True, "status": "proved", "line": req["line"], "proof_status": "Completed"}
        if req["tactic"] == "constructor":
            return {"ok": True, "status": "ok", "line": req["line"], "goals_after": GOALS}
        return {"ok": False, "status": "error", "error": "unknown tactic"}
    results = []
    for i, tac in enumerate(req["tactics"]):
        if tac.startswith("exact foo"):
            item = {
                "status": "error",
                "ok": False,
                "diagnostics": [
                    {"line": req["line"], "col": 8, "severity": "error", "message": "Unknown identifier `foo`\nmore"}
                ],
            }
        elif tac == "constructor":
            item = {"status": "ok", "ok": True, "goals_after": GOALS, "diagnostics": []}
        elif tac == "slow":
            item = {"status": "timeout", "ok": False, "error": "Tactic timed out after 60000 ms"}
        elif tac == "rfl":
            item = {"status": "proved", "ok": True, "goals_after": [], "proof_status": "Completed"}
        elif tac == "exact?":
            found = {"line": req["line"], "col": 2, "severity": "information"}
            found["message"] = "Try this:\n  [apply] exact Nat.add_comm a b"
            item = {"status": "proved", "ok": True, "goals_after": [], "diagnostics": [found]}
        elif tac == "apply?":
            at = {"line": req["line"], "col": 2, "severity": "information"}
            tries = [
                f"Try this:\n  [apply] refine lemma{k} ?_\n  -- Remaining subgoals:\n  -- ⊢ p{k}" for k in range(10)
            ]
            tries.append("found a partial proof, but the corresponding tactic failed:\n  refine broken ?_")
            item = {"status": "error", "ok": False, "proof_status": "proof contains sorry"}
            item["diagnostics"] = [{**at, "message": m} for m in tries]
        else:
            item = {"status": "cancelled", "ok": False}
        results.append({"index": i, "tactic": tac, **item})
    proved = next((r for r in results if r["status"] == "proved"), None)
    any_ok = any(r["ok"] for r in results)
    return {
        "ok": bool(proved) or any_ok,
        "status": "proved" if proved else "ok" if any_ok else "error",
        "line": req["line"],
        "proved_index": proved["index"] if proved else None,
        "proved_tactic": proved["tactic"] if proved else None,
        "results": results,
    }


class FakeDaemon:
    """Answers `ping`, `try` and `try_many` on `<sessions>/session.sock`, keeping the requests."""

    def __init__(self, sessions: Path) -> None:
        self.requests: list[dict] = []
        self.server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.server.bind(str(sessions / "session.sock"))
        self.server.listen()
        threading.Thread(target=self.serve, daemon=True).start()

    def serve(self) -> None:
        while True:
            try:
                conn, _ = self.server.accept()
            except OSError:
                return
            with conn:
                req = json.loads(conn.makefile("rb").readline())
                if req["op"] == "ping":
                    res = {"ok": True}
                else:
                    self.requests.append(req)
                    res = answer(req)
                conn.sendall(json.dumps(res).encode() + b"\n")

    def close(self) -> None:
        try:
            self.server.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        self.server.close()


class TestLeanmrTryWrapper(unittest.TestCase):
    def setUp(self) -> None:
        if not HAS_LEANBOOST:
            self.skipTest("leanboost needed: the worker's dependency, or a source tree in LEANBOOST_SRC")
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanmr-try-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "sessions").mkdir()
        self.daemon = FakeDaemon(self.tmp / "sessions")
        self.addCleanup(self.daemon.close)
        (self.tmp / "T.lean").write_text("theorem t (a b : Nat) (h : a = b) : b = a := by\n  sorry\n")

    def test_a_theorem_in_place_of_a_line(self) -> None:
        out = self.run_try("T.lean", "Foo.t", "rfl", "--sorry", "2")
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertEqual((self.daemon.requests[-1]["line"], self.daemon.requests[-1]["sorry"]), ("Foo.t", 2))
        self.assertIsNone(self.daemon.requests[-1]["col"])
        self.run_try("T.lean", "t", "constructor", "rfl")
        self.assertEqual((self.daemon.requests[-1]["op"], self.daemon.requests[-1]["line"]), ("try_many", "t"))

    def test_two_line_numbers_are_a_usage_error(self) -> None:
        """What `$(grep -n sorry ...)` gives for a file with two of them: the second is no tactic."""
        self.assertEqual(self.run_try("T.lean", "2", "5", "rfl").returncode, 2)
        self.assertEqual(self.daemon.requests, [])

    def run_try(self, *args: str) -> subprocess.CompletedProcess:
        env = {**os.environ, "LEANMR_SESSION_DIR": str(self.tmp / "sessions")}
        return subprocess.run(
            [sys.executable, ROOT / "scripts/leanmr-try", *args],
            capture_output=True,
            text=True,
            env=env,
            cwd=self.tmp,
        )

    def test_one_tactic_keeps_the_try_request_and_output(self) -> None:
        r = self.run_try("T.lean", "2", "rfl")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout, "leanmr-try: closes the goals at T.lean:2\n")
        req = self.daemon.requests[-1]
        self.assertEqual((req["op"], req["tactic"], req["col"]), ("try", "rfl", None))

    def test_one_tactic_with_a_trailing_column(self) -> None:
        r = self.run_try("T.lean", "2", "constructor", "3")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(self.daemon.requests[-1]["col"], 3)
        self.assertIn("leanmr-try: 2 goal(s) left\n--- goal 1/2 ---\ncase left", r.stdout)

    def test_several_tactics_go_in_one_try_many_request(self) -> None:
        r = self.run_try("T.lean", "2", "exact foo", "constructor", "rfl", "simp", "--col", "2")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(len(self.daemon.requests), 1)
        req = self.daemon.requests[0]
        self.assertEqual(req["op"], "try_many")
        self.assertEqual(req["tactics"], ["exact foo", "constructor", "rfl", "simp"])
        self.assertEqual((req["col"], req["stop_on_proved"], req["max_parallel"]), (2, True, 4))
        lines = r.stdout.splitlines()
        self.assertEqual(lines[0], "[1] error     exact foo  -- T.lean:2:8: Unknown identifier `foo`")
        self.assertEqual(lines[1], "[2] ok        constructor  -- 2 goal(s) left")
        self.assertEqual(lines[2], "[3] proved    rfl  -- closes the goals")
        self.assertEqual(lines[3], "[4] cancelled simp  -- not run: another tactic closed the goals")
        # A tactic closed the goals: the others' goals are left out.
        self.assertEqual(lines[4:], ["leanmr-try: [3] `rfl` closes the goals at T.lean:2"])

    def test_the_proof_a_search_found_is_printed(self) -> None:
        r = self.run_try("T.lean", "3", "exact foo", "exact?")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("--- [2] exact? suggests:\n  exact Nat.add_comm a b\n", r.stdout)

    def test_partial_suggestions_are_printed_whole_and_capped(self) -> None:
        r = self.run_try("T.lean", "3", "exact foo", "apply?")
        self.assertIn("no complete proof; suggestions below", r.stdout)
        self.assertIn("  refine lemma0 ?_\n  -- Remaining subgoals:\n  -- ⊢ p0\n", r.stdout)
        self.assertIn("refine lemma7 ?_", r.stdout)
        self.assertNotIn("refine lemma8 ?_", r.stdout)
        self.assertIn("(2 more)", r.stdout)
        self.assertNotIn("broken", r.stdout)

    def test_tactics_from_a_file(self) -> None:
        (self.tmp / "try.txt").write_text(
            "  exact foo\n    |>.symm\n---\n\n  constructor\n  · rfl\n  · simp\n---\n---\nrfl\n", encoding="utf-8"
        )
        r = self.run_try("T.lean", "2", "--tactics", "try.txt")
        self.assertEqual(r.returncode, 0, r.stderr)
        req = self.daemon.requests[-1]
        self.assertEqual(req["op"], "try_many")
        # Common indentation removed, inner indentation and newlines kept, empty blocks dropped.
        self.assertEqual(req["tactics"], ["exact foo\n  |>.symm", "constructor\n· rfl\n· simp", "rfl"])
        lines = r.stdout.splitlines()
        self.assertEqual(lines[0], "[1] error     exact foo …  -- T.lean:2:8: Unknown identifier `foo`")
        self.assertEqual(lines[-1], "leanmr-try: [3] `rfl` closes the goals at T.lean:2")

    def test_one_tactic_from_a_file_uses_try(self) -> None:
        (self.tmp / "one.txt").write_text("constructor\n", encoding="utf-8")
        r = self.run_try("T.lean", "2", "--tactics", "one.txt", "--col", "2")
        self.assertEqual(r.returncode, 0, r.stderr)
        req = self.daemon.requests[-1]
        self.assertEqual((req["op"], req["tactic"], req["col"]), ("try", "constructor", 2))

    def test_unreadable_or_empty_tactics_file(self) -> None:
        (self.tmp / "empty.txt").write_text("---\n\n---\n", encoding="utf-8")
        for name in ("missing.txt", "empty.txt"):
            with self.subTest(name=name):
                self.assertEqual(self.run_try("T.lean", "2", "--tactics", name).returncode, 2)
        self.assertEqual(self.daemon.requests, [])

    def test_no_tactic_closes_the_goals(self) -> None:
        r = self.run_try("T.lean", "2", "constructor", "slow")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("[2] timeout   slow  -- timed out after 60s", r.stdout)
        self.assertIn("--- [1] constructor leaves:\n  --- goal 1/2 ---\n  case left", r.stdout)

    def test_every_tactic_fails(self) -> None:
        r = self.run_try("T.lean", "2", "exact foo", "exact foo.bar")
        self.assertEqual(r.returncode, 1)
        self.assertIn("leanmr-try: no tactic ran without errors", r.stderr)

    def test_usage_errors(self) -> None:
        for args in (("T.lean", " ", "rfl"), ("T.lean", "2"), ("T.lean", "2", "rfl", "--col"), ("T.lean", "2", " ")):
            with self.subTest(args=args):
                self.assertEqual(self.run_try(*args).returncode, 2)
        self.assertEqual(self.daemon.requests, [])

    def test_no_session(self) -> None:
        r = subprocess.run(
            [sys.executable, ROOT / "scripts/leanmr-try", "T.lean", "2", "rfl", "simp"],
            capture_output=True,
            text=True,
            env={k: v for k, v in os.environ.items() if k != "LEANMR_SESSION_DIR"},
            cwd=self.tmp,
        )
        self.assertEqual(r.returncode, 2)
        self.assertIn("no live session", r.stderr)


if __name__ == "__main__":
    unittest.main()
