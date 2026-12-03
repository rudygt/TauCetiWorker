#!/usr/bin/env python3
"""scripts/leanmr-check: applies Lean's own fixes, keeps them only when the re-check adds nothing,
and names close declarations for an unknown identifier. The session is a scripted stand-in."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEANMR_SRC = Path(os.environ.get("LEANMR_SRC") or Path.home() / "repos/misc/leanmr/src")

# A stand-in for the session: diagnostics computed from the file's text, the way Lean reports them.
FAKE_SESSION = textwrap.dedent('''
    import json, os
    from pathlib import Path

    def session_rpc(sessions, req, timeout):
        text = Path(req["file_path"]).read_text(encoding="utf-8")
        log = Path(sessions) / "calls"
        log.write_text(log.read_text() + "check\\n" if log.exists() else "check\\n")
        diags = []
        for n, line in enumerate(text.splitlines(), 1):
            for name in ("Nat.mul_one", "Nat.zero_add"):
                if name in line and "simp only" in line:
                    c = line.index(name)
                    diags.append(dict(line=n, col=c, end_line=n, end_col=c + len(name), severity="error",
                                      message=f"This simp argument is unused:\\n  {name}\\n\\nHint: Omit it."))
            if "continuous_subtype_val" in line:
                c = line.index("continuous_subtype_val")
                diags.append(dict(line=n, col=c, end_line=n, end_col=c + 22, severity="error",
                                  message="Unknown identifier `continuous_subtype_val`"))
            if os.environ.get("FAKE_BREAKS") and "simp only [Nat.add_zero]" in line:
                diags.append(dict(line=n, col=2, end_line=n, end_col=6, severity="error", message="unsolved goals"))
        return {"ok": not diags, "diagnostics": diags}
''')


class TestLeanmrCheckWrapper(unittest.TestCase):
    def setUp(self) -> None:
        if not (LEANMR_SRC / "leanmr" / "autofix.py").is_file():
            self.skipTest("LeanMR source with autofix.py needed")
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanmr-check-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        src = self.tmp / "src" / "leanmr"
        src.mkdir(parents=True)
        (src / "__init__.py").write_text("")
        (src / "file_session.py").write_text(FAKE_SESSION)
        shutil.copy(LEANMR_SRC / "leanmr" / "autofix.py", src / "autofix.py")
        (self.tmp / "sessions").mkdir()
        db = self.tmp / "store.sqlite"
        conn = sqlite3.connect(db)
        conn.execute("CREATE TABLE catalog (decl_name TEXT, module TEXT, source_pkg TEXT, kind TEXT)")
        conn.execute("INSERT INTO catalog VALUES ('continuous_subtypeVal', 'Mathlib.Topology.Constructions', 'mathlib', 'user')")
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
        environ = dict(os.environ, LEANMR_SRC=str(self.tmp / "src"), LEANMR_SESSION_DIR=str(self.tmp / "sessions"),
                       LEANMR_ROOT=str(self.tmp), LEANMR_LEMMA_DB=str(self.tmp / "store.sqlite"), **env)
        return subprocess.run([sys.executable, ROOT / "scripts/leanmr-check", *args, str(self.file)],
                              capture_output=True, text=True, env=environ, cwd=self.tmp)

    def test_fixes_are_applied_and_reported_and_unknown_names_get_suggestions(self) -> None:
        out = self.run_check()
        self.assertEqual(out.returncode, 1, out.stderr)  # the unknown identifier remains
        self.assertIn("simp only [Nat.add_zero]\n", self.file.read_text(encoding="utf-8"))
        self.assertIn("fixed: removed unused simp argument(s) `Nat.mul_one`, `Nat.zero_add` (line 2)", out.stdout)
        self.assertNotIn("simp argument is unused", out.stdout)  # the report is the re-check's
        self.assertIn("did you mean `continuous_subtypeVal` (Mathlib.Topology.Constructions)", out.stdout)
        self.assertIn("1 error(s), 0 warning(s)", out.stdout)

    def test_fixes_that_change_other_diagnostics_are_undone(self) -> None:
        out = self.run_check(FAKE_BREAKS="1")
        self.assertEqual(self.file.read_text(encoding="utf-8"), self.original)
        self.assertIn("suggested edits were not kept", out.stdout)
        self.assertIn("This simp argument is unused", out.stdout)

    def test_no_fix_leaves_the_file_alone(self) -> None:
        for args, env in ((("--no-fix",), {}), ((), {"LEANMR_CHECK_FIX": "0"})):
            out = self.run_check(*args, **env)
            self.assertEqual(self.file.read_text(encoding="utf-8"), self.original)
            self.assertIn("This simp argument is unused", out.stdout)
            self.assertEqual(out.returncode, 1)


if __name__ == "__main__":
    unittest.main()
