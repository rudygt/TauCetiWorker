#!/usr/bin/env python3
"""Tests for fast_verify's read-only cache env, typed header edges, and wave early-cutoff."""

import _isolated_state  # noqa: F401
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from leanmr import fast_verify


class TestFastVerify(unittest.TestCase):
    def test_readonly_cache_env(self) -> None:
        # Truthy LAKE_ARTIFACT_CACHE is unset so Lake reads/unpacks caches without writing back.
        self.assertNotIn("LAKE_ARTIFACT_CACHE", fast_verify._readonly_cache_env({"LAKE_ARTIFACT_CACHE": "1"}))
        self.assertNotIn("LAKE_ARTIFACT_CACHE", fast_verify._readonly_cache_env({"LAKE_ARTIFACT_CACHE": "true"}))
        # Explicit opt-outs stay intact.
        self.assertEqual(fast_verify._readonly_cache_env({"LAKE_ARTIFACT_CACHE": "0"})["LAKE_ARTIFACT_CACHE"], "0")
        self.assertEqual(
            fast_verify._readonly_cache_env({"LAKE_ARTIFACT_CACHE": "false"})["LAKE_ARTIFACT_CACHE"], "false"
        )
        # Escape hatch preserves writability.
        env = {"LAKE_ARTIFACT_CACHE": "1", "TAUCETI_VERIFY_CACHE_WRITABLE": "1"}
        self.assertEqual(fast_verify._readonly_cache_env(env)["LAKE_ARTIFACT_CACHE"], "1")

    def test_header_import_edges_and_classification(self) -> None:
        text = """
        /- leading comment -/
        module
        public import TauCeti.A
        meta import TauCeti.B
        public meta import TauCeti.C
        import all TauCeti.D
        import TauCeti.E
        import Mathlib.Data.Nat.Basic
        def x := 1
        """
        is_mod, edges = fast_verify.header_import_edges(text, complete=True)
        self.assertTrue(is_mod)
        self.assertEqual(
            edges,
            [
                ("TauCeti.A", True, False, False),
                ("TauCeti.B", False, True, False),
                ("TauCeti.C", True, True, False),
                ("TauCeti.D", False, False, True),
                ("TauCeti.E", False, False, False),
                ("Mathlib.Data.Nat.Basic", False, False, False),
            ],
        )
        # Backward-compatible wrapper still returns plain module names.
        self.assertEqual(
            fast_verify.header_imports(text, complete=True),
            ["TauCeti.A", "TauCeti.B", "TauCeti.C", "TauCeti.D", "TauCeti.E", "Mathlib.Data.Nat.Basic"],
        )
        ctx = fast_verify.Context(
            root=Path("."),
            policy="ordinary",
            selected={},
            official=SimpleNamespace(LEAN_ROOT="TauCeti"),
            env={},
            work=Path("."),
        )
        prop, priv, imp_all = ctx.classify_edges(is_mod, edges)
        self.assertEqual(prop, ["TauCeti.A", "TauCeti.B", "TauCeti.C", "TauCeti.D"])
        self.assertEqual(priv, ["TauCeti.E"])
        self.assertEqual(imp_all, ["TauCeti.D"])

    def test_wave_early_cutoff_stops_at_unchanged_private_boundary(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-waves-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        cache_dir = tmp / "lake_cache"
        rev_dir = cache_dir / "revisions/TauCeti"
        rev_dir.mkdir(parents=True)
        ci_hashes = {"A": "1" * 16, "B": "2" * 16, "C": "3" * 16, "D": "4" * 16, "E": "5" * 16}
        (rev_dir / "deadbeef.jsonl").write_text(
            '"2026-03-17"\n' + "".join(json.dumps([h, f"{i:016x}.ltar"]) + "\n" for i, h in enumerate(ci_hashes.values()))
        )

        # Graph:
        #   A (changed) <- public import -- B
        #   B           <- private import - C (boundary: rebuilds, keeps identical public .olean)
        #   C           <- public import -- D (must NOT be built!)
        #   B           <- private import - E (boundary: rebuilds, DOES change public .olean)
        #   E           <- public import -- F (MUST be built in wave 2!)
        edges = {
            "TauCeti.A": [[], [], []],
            "TauCeti.B": [["TauCeti.A"], [], []],
            "TauCeti.C": [[], ["TauCeti.B"], []],
            "TauCeti.D": [["TauCeti.C"], [], []],
            "TauCeti.E": [[], ["TauCeti.B"], []],
            "TauCeti.F": [["TauCeti.E"], [], []],
        }

        def write_trace(mod: str, dep_hash: str, olean: str, *, local: bool = False) -> None:
            p = tmp / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".trace")
            p.parent.mkdir(parents=True, exist_ok=True)
            row = {
                "schemaVersion": "2025-09-10",
                "depHash": dep_hash,
                "outputs": {
                    "m": True,
                    "o": [f"{olean}.olean", f"{olean}.olean.server", f"{olean}.olean.private"],
                    "rs": f"{olean}.ir.sig",
                    "r": f"{olean}.ir",
                },
            }
            if local:
                row.update(synthetic=False, inputs=[], log=[])
            p.write_text(json.dumps(row))

        # Pre-wave CI traces on disk
        write_trace("TauCeti.A", ci_hashes["A"], "a0")
        write_trace("TauCeti.C", ci_hashes["C"], "c0")
        write_trace("TauCeti.E", ci_hashes["E"], "e0")

        ctx = fast_verify.Context(
            root=tmp,
            policy="ordinary",
            selected={"modules": ["TauCeti.A"], "changed": ["TauCeti/A.lean"], "merge_base": "deadbeef"},
            official=SimpleNamespace(LEAN_ROOT="TauCeti"),
            env={"LAKE_CACHE_DIR": str(cache_dir), "LAKE_ARTIFACT_CACHE": "1"},
            work=tmp,
        )
        ctx.__dict__["base_paths"] = frozenset(f"TauCeti/{m}.lean" for m in "ABCDEF")
        ctx.__dict__["base_graph_edges"] = edges
        for m in "ABCDEF":
            p = tmp / f"TauCeti/{m}.lean"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("module\n")

        calls: list[tuple[list[str], dict]] = []

        def fake_run(cmd, *, env, check):
            calls.append((cmd, env))
            targets = [a.lstrip("+") for a in cmd if a.startswith("+")]
            if "TauCeti.A" in targets:
                write_trace("TauCeti.A", "a" * 16, "a1", local=True)  # public .olean changed
            if "TauCeti.C" in targets:
                write_trace("TauCeti.C", "c" * 16, "c0", local=True)  # rebuilt, SAME public .olean -> cutoff!
            if "TauCeti.E" in targets:
                write_trace("TauCeti.E", "e" * 16, "e1", local=True)  # rebuilt, NEW public .olean -> propagate!
            if "TauCeti.F" in targets:
                write_trace("TauCeti.F", "f" * 16, "f1", local=True)

        with patch.object(fast_verify.subprocess, "run", side_effect=fake_run):
            fast_verify.build(ctx)

        wave_targets = [[a.lstrip("+") for a in cmd if a.startswith("+")] for cmd, _ in calls]
        self.assertEqual(
            wave_targets,
            [
                ["TauCeti.A"],
                ["TauCeti.B", "TauCeti.C", "TauCeti.E"],
                ["TauCeti.F"],
            ],
        )
        # TauCeti.D was never touched, and LAKE_ARTIFACT_CACHE was unset on every lake call.
        self.assertEqual(ctx.build_scope, 5)
        self.assertEqual(ctx.full_affected, 6)
        self.assertEqual(ctx.build_waves, 3)
        for _, env in calls:
            self.assertNotIn("LAKE_ARTIFACT_CACHE", env)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "Lean/Lake needed for native fixture")
    def test_real_lake_readonly_cache_unpacks_ltar_without_writing_private_cache(self) -> None:
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        if not (prefix / "bin/leantar").is_file():
            self.skipTest("toolchain has no leantar")
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-ro-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        project = tmp / "project"
        project.mkdir()
        (project / "lakefile.toml").write_text(
            'name = "ro_fixture"\n[[lean_lib]]\nname = "RoFixture"\nroots = ["RoFixture"]\n'
        )
        (project / "RoFixture.lean").write_text("module\npublic def val : Nat := 7\n")
        base_env = dict(os.environ, PATH=str(prefix / "bin") + ":" + os.environ["PATH"])
        base_env.pop("LAKE_ARTIFACT_CACHE", None)

        def lake(*args, extra=None):
            env = {**base_env, **(extra or {})}
            return subprocess.run(
                [str(prefix / "bin/lake"), *args],
                cwd=project,
                env=env,
                check=True,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            ).stdout

        # Build once to produce an .ltar archive, then seed a private cache with ONLY the .ltar mapping.
        lake("build", "+RoFixture:ltar", extra={"LAKE_ARTIFACT_CACHE": "0"})
        ltar = project / ".lake/build/ir/RoFixture.ltar"
        dep_hash = json.loads((project / ".lake/build/lib/lean/RoFixture.trace").read_text())["depHash"]
        from tauceti_worker import expanded_cache

        ltar_hash = expanded_cache.hashes(expanded_cache.native(project, base_env, tmp / "pool"), [ltar], tmp)[str(ltar)]
        cache_dir = tmp / "cache"
        (cache_dir / "artifacts").mkdir(parents=True)
        shutil.copyfile(ltar, cache_dir / "artifacts" / f"{ltar_hash}.ltar")
        (cache_dir / "outputs/ro_fixture").mkdir(parents=True)
        (cache_dir / "outputs/ro_fixture" / f"{dep_hash}.json").write_text(
            json.dumps({"schemaVersion": expanded_cache.SCHEMA, "service": None, "data": f"{ltar_hash}.ltar"})
        )
        # Clean checkout build dir, then run `lake build` with _readonly_cache_env (LAKE_ARTIFACT_CACHE unset).
        shutil.rmtree(project / ".lake/build")
        ro_env = fast_verify._readonly_cache_env({**base_env, "LAKE_CACHE_DIR": str(cache_dir), "LAKE_ARTIFACT_CACHE": "1"})
        out = subprocess.run(
            [str(prefix / "bin/lake"), "build", "+RoFixture"],
            cwd=project,
            env=ro_env,
            check=True,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        ).stdout
        self.assertIn("Unpacked RoFixture", out)
        self.assertNotIn("Built RoFixture", out)
        # Private cache artifacts dir MUST still contain ONLY the single .ltar (0 unpacked copies written!).
        self.assertEqual(sorted(p.name for p in (cache_dir / "artifacts").iterdir()), [f"{ltar_hash}.ltar"])
        # And the mapping stayed an archive string.
        self.assertEqual(
            json.loads((cache_dir / "outputs/ro_fixture" / f"{dep_hash}.json").read_text())["data"],
            f"{ltar_hash}.ltar",
        )


if __name__ == "__main__":
    unittest.main()
