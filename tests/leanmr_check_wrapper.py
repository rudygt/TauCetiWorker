#!/usr/bin/env python3
"""scripts/leanmr-check over leanboost's `check`: applies Lean's own fixes, keeps them only when the
re-check adds nothing, names close declarations for an unknown identifier, and falls back to
`lake build` when the round has no session or the session cannot check a file. The daemon is a
scripted stand-in on the session socket; leanboost's own client code runs unchanged."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import importlib.machinery
import importlib.util
import json
import os
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
# The leanboost release the worker installs, or the source tree LEANBOOST_SRC names instead (as the script).
LEANBOOST_SRC = os.environ.get("LEANBOOST_SRC")
HAS_LEANBOOST = (
    (Path(LEANBOOST_SRC) / "leanboost" / "check.py").is_file()
    if LEANBOOST_SRC
    else importlib.util.find_spec("leanboost") is not None
)


def diagnostics(text: str, breaks: bool) -> list[dict]:
    """The diagnostics Lean reports for the test file, computed from its text."""
    diags = []
    for n, line in enumerate(text.splitlines(), 1):
        for name in ("Nat.mul_one", "Nat.zero_add"):
            if name in line and "simp only" in line:
                c = line.index(name)
                diags.append(
                    dict(
                        line=n,
                        col=c,
                        end_line=n,
                        end_col=c + len(name),
                        severity="error",
                        message=f"This simp argument is unused:\n  {name}\n\nHint: Omit it.",
                    )
                )
        if "continuous_subtype_val" in line:
            c = line.index("continuous_subtype_val")
            diags.append(
                dict(
                    line=n,
                    col=c,
                    end_line=n,
                    end_col=c + 22,
                    severity="error",
                    message="Unknown identifier `continuous_subtype_val`",
                )
            )
        if breaks and "simp only [Nat.add_zero]" in line:
            diags.append(dict(line=n, col=2, end_line=n, end_col=6, severity="error", message="`simp` made no progress"))
    return diags


class FakeDaemon:
    """Answers `ping` and `check` on `<sessions>/session.sock` the way the session daemon does."""

    def __init__(self, sessions: Path) -> None:
        self.breaks = self.unchecked = False
        self.checks = 0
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
                elif req["op"] == "goals":
                    place = {"line": req["line"], "col": req["col"]}
                    res = {"ok": True, **place, "goals_before": ["n : Nat\n⊢ n + 0 = n"]}
                elif self.unchecked:
                    res = {"ok": False, "error": "worker crashed"}
                else:
                    self.checks += 1
                    diags = diagnostics(Path(req["file_path"]).read_text(encoding="utf-8"), self.breaks)
                    res = {"ok": not diags, "diagnostics": diags}
                conn.sendall(json.dumps(res).encode() + b"\n")

    def close(self) -> None:
        # close() alone leaves a socket blocked in accept() listening; shutdown() wakes it.
        try:
            self.server.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        self.server.close()


class TestLeanmrCheckWrapper(unittest.TestCase):
    def setUp(self) -> None:
        if not HAS_LEANBOOST:
            self.skipTest("leanboost needed: the worker's dependency, or a source tree in LEANBOOST_SRC")
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanmr-check-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "sessions").mkdir()
        self.daemon = FakeDaemon(self.tmp / "sessions")
        self.addCleanup(self.daemon.close)
        bin_dir = self.tmp / "bin"
        bin_dir.mkdir()
        (bin_dir / "lake").write_text('#!/bin/sh\necho "lake $*" >> "$LAKE_LOG"\n')
        (bin_dir / "lake").chmod(0o755)
        db = self.tmp / "store.sqlite"
        conn = sqlite3.connect(db)
        conn.execute("CREATE TABLE catalog (decl_name TEXT, module TEXT, source_pkg TEXT, kind TEXT)")
        conn.execute(
            "INSERT INTO catalog VALUES ('continuous_subtypeVal', 'Mathlib.Topology.Constructions', 'mathlib', 'user')"
        )
        conn.commit()
        conn.close()
        self.file = self.tmp / "Fix.lean"
        self.original = (
            "theorem t (n m : Nat) : n + 0 + m = n + m := by\n"
            "  simp only [Nat.add_zero, Nat.mul_one, Nat.zero_add]\n"
            "example : True := continuous_subtype_val\n"
        )
        self.file.write_text(self.original, encoding="utf-8")

    def run_check(self, *args, **env):
        environ = {
            **os.environ,
            "LEANMR_SESSION_DIR": str(self.tmp / "sessions"),
            "LEANMR_ROOT": str(self.tmp),
            "LEANMR_LEMMA_DB": str(self.tmp / "store.sqlite"),
            "PATH": f"{self.tmp / 'bin'}{os.pathsep}{os.environ['PATH']}",
            "LAKE_LOG": str(self.tmp / "lake.log"),
        }
        for key, value in env.items():
            if value is None:
                environ.pop(key, None)
            else:
                environ[key] = value
        return subprocess.run(
            [sys.executable, ROOT / "scripts/leanmr-check", *args, str(self.file)],
            capture_output=True,
            text=True,
            env=environ,
            cwd=self.tmp,
        )

    def lake_calls(self) -> list[str]:
        log = self.tmp / "lake.log"
        return log.read_text().splitlines() if log.exists() else []

    def test_fixes_are_applied_and_reported_and_unknown_names_get_suggestions(self) -> None:
        out = self.run_check()
        self.assertEqual(out.returncode, 1, out.stderr)  # the unknown identifier remains
        self.assertIn("simp only [Nat.add_zero]\n", self.file.read_text(encoding="utf-8"))
        self.assertIn("fixed: removed unused simp argument(s) `Nat.mul_one`, `Nat.zero_add` (line 2)", out.stdout)
        self.assertNotIn("simp argument is unused", out.stdout)  # the report is the re-check's
        self.assertIn("did you mean `continuous_subtypeVal` (Mathlib.Topology.Constructions)", out.stdout)
        self.assertIn("1 error(s), 0 warning(s)", out.stdout)
        self.assertEqual(self.lake_calls(), [])

    def test_fixes_that_change_other_diagnostics_are_undone(self) -> None:
        self.daemon.breaks = True
        out = self.run_check()
        self.assertEqual(self.file.read_text(encoding="utf-8"), self.original)
        self.assertIn("suggested edits were not kept", out.stdout)
        self.assertIn("This simp argument is unused", out.stdout)

    def test_no_fix_leaves_the_file_alone(self) -> None:
        for args, env in ((("--no-fix",), {}), ((), {"LEANMR_CHECK_FIX": "0"})):
            out = self.run_check(*args, **env)
            self.assertEqual(self.file.read_text(encoding="utf-8"), self.original)
            self.assertIn("This simp argument is unused", out.stdout)
            self.assertEqual(out.returncode, 1)

    def test_a_failed_tactic_shows_the_goal_it_was_run_on(self) -> None:
        self.daemon.breaks = True
        self.file.write_text("theorem t (n : Nat) : n + 0 = n := by\n  simp only [Nat.add_zero]\n", encoding="utf-8")
        shown = "made no progress\ngoal at this tactic on line 2:\nn : Nat\n⊢ n + 0 = n\n"
        out = self.run_check("--no-fix").stdout
        self.assertIn(shown, out)
        self.assertNotIn("leanmr-try", out)
        self.assertNotIn("goal at", self.run_check("--no-fix", LEANMR_CHECK_GOALS="0").stdout)

    def test_a_line_the_style_check_rejects_is_an_error_after_the_summary(self) -> None:
        long = "-- " + "é" * 98
        self.file.write_text(f"theorem t : True := trivial\n{long}\n", encoding="utf-8")
        out = self.run_check("--no-fix")
        self.assertEqual(out.stdout.splitlines()[-1], "Fix.lean:2: error: line has 101 characters, more than 100")
        self.assertEqual(out.returncode, 1)
        self.file.write_text(f"theorem t : True := trivial\n{long[:-1]}\n", encoding="utf-8")
        out = self.run_check("--no-fix")
        self.assertNotIn("characters", out.stdout)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)

    def test_a_file_the_session_cannot_check_is_built_with_lake(self) -> None:
        self.daemon.unchecked = True
        out = self.run_check("--no-fix")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertIn("the round's session could not check these files; running lake build Fix", out.stdout)
        self.assertEqual(self.lake_calls(), ["lake build Fix"])

    def test_without_a_live_session_it_builds_with_lake(self) -> None:
        self.daemon.close()
        out = self.run_check()
        self.assertIn("could not check these files; running lake build Fix", out.stdout)
        self.assertIn("no running session", out.stderr)
        self.assertEqual(self.lake_calls(), ["lake build Fix"])
        self.assertEqual(self.daemon.checks, 0)

    def test_unknown_names_use_checkouts_leanboost_catalog_without_leanmr_store(self) -> None:
        checkout_db = self.tmp / ".lake" / "leanboost" / "lemmas.sqlite"
        checkout_db.parent.mkdir(parents=True)
        conn = sqlite3.connect(checkout_db)
        conn.execute("CREATE TABLE catalog (decl_name TEXT, module TEXT, source_pkg TEXT, kind TEXT)")
        conn.execute("INSERT INTO catalog VALUES ('continuous_subtypeVal', 'From.Checkout', 'mathlib', 'user')")
        conn.commit()
        conn.close()
        for override in (str(self.tmp / "missing-store.sqlite"), None):
            out = self.run_check(LEANMR_LEMMA_DB=override)
            self.assertEqual(out.returncode, 1, out.stderr)
            self.assertIn("did you mean `continuous_subtypeVal` (From.Checkout)", out.stdout)

    def test_unknown_names_fall_back_to_leanmr_store_when_checkout_catalog_is_empty(self) -> None:
        checkout_db = self.tmp / ".lake" / "leanboost" / "lemmas.sqlite"
        checkout_db.parent.mkdir(parents=True)
        conn = sqlite3.connect(checkout_db)
        conn.execute("CREATE TABLE catalog (decl_name TEXT, module TEXT, source_pkg TEXT, kind TEXT)")
        conn.commit()
        conn.close()
        loader = importlib.machinery.SourceFileLoader("leanmr_check_script", str(ROOT / "scripts/leanmr-check"))
        spec = importlib.util.spec_from_loader(loader.name, loader)
        mod = importlib.util.module_from_spec(spec)
        loader.exec_module(mod)
        default_store = self.tmp / "store.sqlite"
        with (
            patch.object(mod, "DEFAULT_LEMMA_DB", default_store),
            patch.dict(os.environ, {}, clear=False),
        ):
            os.environ.pop("LEANMR_LEMMA_DB", None)
            self.assertEqual(mod._lemma_db(self.tmp), str(default_store))
            conn = sqlite3.connect(checkout_db)
            conn.execute("INSERT INTO catalog VALUES ('continuous_subtypeVal', 'From.Checkout', 'mathlib', 'user')")
            conn.commit()
            conn.close()
            self.assertIsNone(mod._lemma_db(self.tmp))
            with patch.object(mod, "DEFAULT_LEMMA_DB", self.tmp / "nonexistent.sqlite"):
                checkout_db.unlink()
                self.assertIsNone(mod._lemma_db(self.tmp))


if __name__ == "__main__":
    unittest.main()
