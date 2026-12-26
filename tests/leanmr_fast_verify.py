#!/usr/bin/env python3
"""Tests for fast_verify's read-only cache env, typed header edges, and wave early-cutoff."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import contextlib
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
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
            '"2026-03-17"\n'
            + "".join(json.dumps([h, f"{i:016x}.ltar"]) + "\n" for i, h in enumerate(ci_hashes.values()))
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

    def _probe_project(self, edges: dict, changed: set, *, known: tuple = ()) -> list[list[str]]:
        """The waves of a build after TauCeti.A changed; `changed` modules get another interface when rebuilt.

        A stand-in for Lake with real hashes: a module's input hash covers what its imports show it."""
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-probes-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        rev_dir = tmp / "lake_cache/revisions/TauCeti"
        rev_dir.mkdir(parents=True)
        names = list(edges)
        subprocess.run(["git", "init", "-q", str(tmp)], check=True)
        for mod in names:
            path = tmp / (mod.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("module\n" + self.extra_header)
        subprocess.run(["git", "-C", str(tmp), "add", "."], check=True)

        def outputs(mod: str, new: bool) -> tuple[str, str]:
            """What importers see, and what `import all` sees, of the published or the changed module."""
            return (
                f"{mod}-{'new' if new and mod in changed else 'old'}",
                f"{mod}-{'new' if new and (mod in changed or mod + '!' in changed) else 'old'}",
            )

        def digest(mod: str, new: bool) -> str:
            prop, priv, alls = edges[mod]
            parts, todo, seen = [str(new and mod == "TauCeti.A")], [*prop, *priv], set()
            while todo:  # public imports are seen through
                dep = todo.pop()
                if dep not in seen:
                    seen.add(dep)
                    parts.append(outputs(dep, new)[0])
                    todo += edges[dep][0]
            return hashlib.sha256("|".join(sorted(parts) + [outputs(d, new)[1] for d in alls]).encode()).hexdigest()[
                :16
            ]

        def write_trace(mod: str, new: bool) -> None:
            path = tmp / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".trace")
            path.parent.mkdir(parents=True, exist_ok=True)
            public, private = outputs(mod, new)
            row = {"depHash": digest(mod, new), "outputs": {"o": [public, public, private], "rs": public, "r": public}}
            if digest(mod, new) != digest(mod, False):
                row["inputs"] = []  # compiled here
            path.write_text(json.dumps(row))

        (rev_dir / "main.jsonl").write_text(
            '"2026-03-17"\n' + "".join(json.dumps([digest(m, False), "0" * 16 + ".ltar"]) + "\n" for m in names)
        )
        for mod in ("TauCeti.A", *known):
            write_trace(mod, False)
        ctx = fast_verify.Context(
            root=tmp,
            policy="ordinary",
            selected={"modules": ["TauCeti.A"], "changed": ["TauCeti/A.lean"], "merge_base": "deadbeef"},
            official=SimpleNamespace(LEAN_ROOT="TauCeti"),
            env={"LAKE_CACHE_DIR": str(tmp / "lake_cache"), "LEANMR_VERIFY_INERT_CUTOFF": "off"},
            work=tmp,
        )
        ctx.__dict__["base_paths"] = frozenset(m.replace(".", "/") + ".lean" for m in names)
        ctx.__dict__["base_graph_edges"] = edges
        waves: list[list[str]] = []

        def lake(_ctx, targets, _env):
            waves.append([t.removeprefix("+").removeprefix("TauCeti.") for t in targets])
            for target in targets:
                write_trace(target.removeprefix("+"), True)

        with patch.object(fast_verify, "lake_build", side_effect=lake):
            fast_verify.build(ctx)
        self.assertEqual(ctx.build_waves, len(waves))
        built = {f"TauCeti.{m}" for wave in waves for m in wave}
        affected = {m for m in names if digest(m, True) != digest(m, False)}
        self.assertLessEqual(affected, built)  # whatever is skipped, CI has with exactly these inputs
        return waves

    extra_header = ""

    @staticmethod
    def _edges(**modules: str) -> dict:
        """`X="pB cC aD"`: X imports B publicly, C privately, and all of D."""
        graph = {}
        for mod, imports in modules.items():
            entry = [[], [], []]
            for item in imports.split():
                name = "TauCeti." + item[1:]
                entry[{"p": 0, "c": 1, "a": 2}[item[0]]].append(name)
                if item[0] == "a":
                    entry[0].append(name)
            graph["TauCeti." + mod] = entry
        return graph

    def test_a_few_probes_replace_the_importers_of_unchanged_modules(self) -> None:
        many = {f"N{i:02}": "pC pD" for i in range(20)} | {f"M{i:02}": f"pN{i:02}" for i in range(20)}
        edges = self._edges(A="", B="pA", C="cB", D="cB", **many)
        waves = self._probe_project(edges, {"TauCeti.A"})
        self.assertEqual(waves, [["A"], ["B", "C", "D"], ["N19"]])  # one module that imports both

    def test_a_changed_module_is_followed_through_its_probe(self) -> None:
        edges = self._edges(A="", B="pA", C="cB", D="cB", N="pC", O="pN", P="cO", Q="cD", R="pQ")
        waves = self._probe_project(edges, {"TauCeti.A", "TauCeti.C"})
        self.assertEqual(waves[:3], [["A"], ["B", "C", "D"], ["N", "Q"]])
        self.assertEqual(sorted({m for w in waves[3:] for m in w}), ["N", "O", "P"])  # not R

    def test_import_all_needs_a_probe_of_its_own_kind(self) -> None:
        edges = self._edges(A="", B="pA", C="cB", N="pC", Z="aC", Y="pZ")
        self.assertEqual(self._probe_project(edges, {"TauCeti.A"})[2:], [["Z"]])
        waves = self._probe_project(edges, {"TauCeti.A", "TauCeti.C!"})  # only what `import all` sees changed
        self.assertEqual(waves[2], ["Z"])
        self.assertIn("Y", waves[3])

    def test_no_probe_when_the_old_outputs_are_known_or_meta_imports_exist(self) -> None:
        edges = self._edges(A="", B="pA", C="cB", N="pC", O="pN")
        self.assertEqual(self._probe_project(edges, {"TauCeti.A"}, known=("TauCeti.C",)), [["A"], ["B", "C"]])
        self.extra_header = "public meta import TauCeti.B\n"
        self.assertEqual(self._probe_project(edges, {"TauCeti.A"})[2:], [["N", "O"]])

    def _git_project(self) -> Path:
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-deleted-"))
        self.addCleanup(shutil.rmtree, tmp, True)

        def git(*a):
            return subprocess.run(["git", "-C", str(tmp), *a], check=True, capture_output=True)

        git("init", "-q", "-b", "main")
        git("config", "user.email", "test@example.invalid")
        git("config", "user.name", "test")
        (tmp / "TauCeti").mkdir()
        (tmp / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n")
        (tmp / "TauCeti/A.lean").write_text("module\n")
        (tmp / "TauCeti/B.lean").write_text("module\npublic import TauCeti.A\n")
        git("add", "-A")
        git("commit", "-qm", "base")
        return tmp

    def test_a_rename_stays_scoped_and_names_the_deleted_module(self) -> None:
        from tauceti_tools import local_scope

        official = SimpleNamespace(scope=local_scope.scope)
        root = self._git_project()
        (root / "TauCeti/A").mkdir()
        subprocess.run(["git", "-C", str(root), "mv", "TauCeti/A.lean", "TauCeti/A/Basic.lean"], check=True)
        official_scope = local_scope.scope(root, "main", "ordinary")
        self.assertEqual((official_scope["mode"], official_scope["reason"]), ("full", "deleted module: TauCeti/A.lean"))
        selected = fast_verify.allow_deletions(official, root, official_scope)
        self.assertEqual(selected["mode"], "scoped")
        self.assertEqual(selected["deleted"], ["TauCeti.A"])
        self.assertEqual(selected["modules"], ["TauCeti.A.Basic"])
        self.assertIn("deleted: TauCeti/A.lean", selected["reason"])

        # A pin change still needs the full check, deletion or not.
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.38.0\n")
        pinned = local_scope.scope(root, "main", "ordinary")
        self.assertEqual(fast_verify.allow_deletions(official, root, pinned)["mode"], "full")

    def _deletion_ctx(self, tmp: Path, modules: list[str], edges: dict) -> "fast_verify.Context":
        ctx = fast_verify.Context(
            root=tmp,
            policy="ordinary",
            selected={
                "modules": modules,
                "deleted": ["TauCeti.A"],
                "changed": ["TauCeti/A.lean", *(f"TauCeti/{m.split('.')[-1]}.lean" for m in modules)],
                "merge_base": "deadbeef",
            },
            official=SimpleNamespace(LEAN_ROOT="TauCeti"),
            env={},
            work=tmp,
        )
        ctx.__dict__["base_paths"] = frozenset(f"TauCeti/{m.split('.')[-1]}.lean" for m in edges)
        ctx.__dict__["base_graph_edges"] = edges
        return ctx

    def test_a_deleted_modules_importers_are_built_and_audited(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-deleted-waves-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        # A is deleted (renamed to N). B imports A publicly and was updated to import N;
        # E still imports A privately and was not touched, so its build must run (and fail).
        # C imports B privately, D imports C publicly; X is unrelated. A itself imported Y, which
        # changed: A must not come back as an importer of Y.
        edges = {
            "TauCeti.A": [["TauCeti.Y"], [], []],
            "TauCeti.B": [["TauCeti.A"], [], []],
            "TauCeti.C": [[], ["TauCeti.B"], []],
            "TauCeti.D": [["TauCeti.C"], [], []],
            "TauCeti.E": [[], ["TauCeti.A"], []],
            "TauCeti.X": [[], [], []],
            "TauCeti.Y": [[], [], []],
        }
        ctx = self._deletion_ctx(tmp, ["TauCeti.B", "TauCeti.N", "TauCeti.Y"], edges)
        (tmp / "TauCeti").mkdir()
        (tmp / "TauCeti/N.lean").write_text("module\n")
        (tmp / "TauCeti/Y.lean").write_text("module\n")
        (tmp / "TauCeti/B.lean").write_text("module\npublic import TauCeti.N\n")
        self.assertEqual(ctx.deleted_importers, ["TauCeti.B", "TauCeti.E"])
        self.assertNotIn("TauCeti.A", ctx.affected_modules)
        self.assertEqual(
            ctx.affected_modules, ["TauCeti.B", "TauCeti.C", "TauCeti.D", "TauCeti.E", "TauCeti.N", "TauCeti.Y"]
        )

        # The import-header audit covers E, which still names the deleted module.
        scripts = tmp / "scripts"
        scripts.mkdir()
        (scripts / "ImportHeaders.lean").write_text("\ndef main : IO Unit := do\n  pure ()\n")
        audited: list[str] = []
        ctx.official.SCRIPTS = scripts
        ctx.official.run = lambda *args, env=None: audited.extend(
            Path(env["LEANMR_CHANGED_SOURCES"]).read_text().split()
        )
        fast_verify.check_imports(ctx)
        self.assertEqual(
            [Path(path).relative_to(tmp).as_posix() for path in audited],
            ["TauCeti/B.lean", "TauCeti/E.lean", "TauCeti/N.lean", "TauCeti/Y.lean"],
        )

        calls: list[list[str]] = []
        with patch.object(fast_verify.subprocess, "run", side_effect=lambda cmd, **kw: calls.append(cmd)):
            fast_verify.build(ctx)
        waves = [[a.lstrip("+") for a in cmd if a.startswith("+")] for cmd in calls]
        self.assertEqual(waves[0], ["TauCeti.B", "TauCeti.N", "TauCeti.Y"])
        self.assertIn("TauCeti.E", {m for wave in waves for m in wave})
        self.assertTrue(all(wave for wave in waves), "an empty target list builds the whole library")
        self.assertNotIn("TauCeti.A", {m for wave in waves for m in wave})
        self.assertNotIn("TauCeti.X", {m for wave in waves for m in wave})

    def test_a_pure_deletion_builds_only_the_importers(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-pure-deletion-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        edges = {
            "TauCeti.A": [[], [], []],
            "TauCeti.E": [[], ["TauCeti.A"], []],
            "TauCeti.F": [["TauCeti.E"], [], []],
            "TauCeti.X": [[], [], []],
        }
        ctx = self._deletion_ctx(tmp, [], edges)
        calls: list[list[str]] = []
        with patch.object(fast_verify.subprocess, "run", side_effect=lambda cmd, **kw: calls.append(cmd)):
            fast_verify.build(ctx)
        self.assertTrue(calls)
        for cmd in calls:
            self.assertTrue([a for a in cmd if a.startswith("+")], f"whole-library build: {cmd}")
        built = {a.lstrip("+") for cmd in calls for a in cmd if a.startswith("+")}
        self.assertIn("TauCeti.E", built)
        self.assertNotIn("TauCeti.X", built)

    def test_a_full_build_that_would_fill_the_disk_is_refused(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-space-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        for name in ("A", "B", "C", "D"):
            (tmp / "TauCeti").mkdir(exist_ok=True)
            (tmp / f"TauCeti/{name}.lean").write_text("module\n")
        (tmp / "TauCeti.lean").write_text("module\n")
        built = tmp / ".lake/build/lib/lean/TauCeti"
        built.mkdir(parents=True)
        (built / "A.olean").write_bytes(b"")
        per = fast_verify.UNPACKED_MODULE_BYTES
        need = 4 * per + fast_verify.FULL_BUILD_RESERVE_BYTES  # B, C, D and the root module

        def usage(free):
            return patch.object(fast_verify.shutil, "disk_usage", return_value=SimpleNamespace(free=free))

        with usage(need - 1):
            with self.assertRaisesRegex(OSError, "unpack 4 modules"):
                fast_verify.require_space_for_full_build(tmp, "TauCeti", {})
            fast_verify.require_space_for_full_build(tmp, "TauCeti", {"LEANMR_VERIFY_SPACE_CHECK": "0"})
        with usage(need):
            fast_verify.require_space_for_full_build(tmp, "TauCeti", {})

    def test_scoped_dot_notation_matches_the_official_lint_and_reads_only_changed_files(self) -> None:
        import tauceti_tools

        SCRIPTS = Path(tauceti_tools.__file__).parent / "assets/scripts"

        tmp = Path(tempfile.mkdtemp(prefix="test-fv-dot-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        for path, text in {
            "Mathlib/Foo.lean": "namespace Foo\nend Foo\nnamespace Bar\nend Bar\n",
            # A changes. Foo.bar is a finding; Bar.baz is not, because the unchanged C owns TauCeti.Bar.
            "TauCeti/A.lean": "module\nnamespace TauCeti\ntheorem Foo.bar (x : Foo) : True := trivial\n"
            "theorem Bar.baz (x : Bar) : True := trivial\nend TauCeti\n",
            "TauCeti/C.lean": "module\nnamespace TauCeti\nstructure Bar : Type where\nend TauCeti\n",
        }.items():
            (tmp / path).parent.mkdir(parents=True, exist_ok=True)
            (tmp / path).write_text(text)
        (tmp / "mods.txt").write_text("TauCeti.A\n")
        (tmp / "baseline.txt").write_text("")
        args = [
            *("--baseline", tmp / "baseline.txt", "--mathlib-root", tmp / "Mathlib", "--source-root", tmp / "TauCeti"),
            *("--context-cache", tmp / "context.json", "--only-modules", tmp / "mods.txt"),
            *("--base-source-root", tmp / "TauCeti"),
        ]

        def run(*cmd):
            return subprocess.run([sys.executable, *map(str, cmd)], capture_output=True, text=True)

        official = run(SCRIPTS / "lint-dot-notation.py", *args)

        def entries():
            return json.loads((tmp / "context.json").read_text())["entries"]

        context = entries()  # the official lint's parsing context: every source's entry
        driver = ROOT / "leanmr/dot_notation_scoped.py"
        scoped = [driver, SCRIPTS, tmp / "cache", "manifest", "library", "--", *args]
        first = run(*scoped)
        self.assertEqual(official.returncode, 1, official.stderr)
        self.assertIn("TauCeti.Foo.bar", official.stdout)
        self.assertNotIn("TauCeti.Bar.baz", official.stdout)

        def drop(out):
            return [line for line in out.splitlines() if "parsed context" not in line]

        self.assertEqual((first.returncode, drop(first.stdout)), (1, drop(official.stdout)), first.stderr)

        # Warm: neither Mathlib nor an unchanged source is read again, and the official lint's
        # parsing context keeps every entry (a narrowed run must not save over it).
        shutil.rmtree(tmp / "Mathlib")
        (tmp / "Mathlib").mkdir()
        (tmp / "TauCeti/C.lean").chmod(0)
        self.addCleanup((tmp / "TauCeti/C.lean").chmod, 0o644)
        second = run(*scoped)
        self.assertEqual((second.returncode, drop(second.stdout)), (1, drop(official.stdout)), second.stderr)
        self.assertEqual(entries(), context)

        # A new library tree recomputes ownership with the namespaces still cached, and that
        # save must keep the Mathlib entries the official lint needs when ownership changes.
        (tmp / "TauCeti/C.lean").chmod(0o644)
        third = run(*scoped[:4], "library2", *scoped[5:])
        self.assertEqual((third.returncode, drop(third.stdout)), (1, drop(official.stdout)), third.stderr)
        self.assertEqual(entries(), context)

    def test_ownership_at_a_merge_base_reads_only_sources_new_to_this_machine(self) -> None:
        import tauceti_tools

        SCRIPTS = Path(tauceti_tools.__file__).parent / "assets/scripts"
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-dot-blobs-"))
        self.addCleanup(shutil.rmtree, tmp, True)

        def git(*args) -> str:
            who = ("-c", "user.name=t", "-c", "user.email=t@example.org", "-c", "core.autocrlf=false")
            return subprocess.check_output(["git", *who, "-C", str(tmp), *args], text=True).strip()

        def write(path: str, text: str) -> None:
            (tmp / path).parent.mkdir(parents=True, exist_ok=True)
            (tmp / path).write_bytes(text.encode())

        def owns(name: str) -> str:
            return f"module\nnamespace TauCeti\nstructure {name} : Type where\nend TauCeti\n"

        use = "module\nnamespace TauCeti\ntheorem Foo.bar (x : Foo) : True := trivial\nend TauCeti\n"
        git("init", "-q")
        write("Mathlib/Foo.lean", "namespace Foo\nend Foo\n")
        write("TauCeti/A.lean", "module\n")
        write("TauCeti/B.lean", owns("Bar"))
        write("TauCeti/Sub/Ünï.lean", owns("Foo").replace("\n", "\r\n"))
        for i in range(260):  # enough for the worker processes
            write(f"TauCeti/Many/M{i}.lean", owns(f"M{i}"))
        write("TauCeti/note.txt", "structure Not : Type where\n")
        (tmp / "mods.txt").write_text("TauCeti.A\n")
        (tmp / "baseline.txt").write_text("")
        git("add", "TauCeti")
        git("commit", "-qm", "one")
        cache = tmp / "cache"

        def lint(tree: str, *changes: str) -> subprocess.CompletedProcess:
            return subprocess.run(
                [
                    *map(str, (sys.executable, ROOT / "leanmr/dot_notation_scoped.py", SCRIPTS, cache, "m", tree)),
                    *changes,
                    *("--", "--baseline", str(tmp / "baseline.txt"), "--mathlib-root", str(tmp / "Mathlib")),
                    *("--source-root", str(tmp / "TauCeti"), "--context-cache", str(tmp / "context.json")),
                    *("--only-modules", str(tmp / "mods.txt"), "--base-source-root", str(tmp / "TauCeti")),
                ],
                capture_output=True,
                text=True,
            )

        def ownership(tree: str) -> set:
            (path,) = cache.glob(f"ownership-*-{tree}.json")
            return {".".join(parts) for parts in json.loads(path.read_text())}

        one = git("rev-parse", "HEAD:TauCeti")
        write("TauCeti/A.lean", use + owns("New"))
        done = lint(one, json.dumps([["TauCeti", "New"]]))
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)  # Foo is owned by the CRLF source
        self.assertIn("263 of 263 sources at the merge base were new here, 263 parsed", done.stdout)
        many = {f"TauCeti.M{i}" for i in range(260)}
        # Kept although the change adds ownership, and without what it adds.
        self.assertEqual(ownership(one), {"TauCeti.Bar", "TauCeti.Foo", *many})

        # Another base: only the source that differs is read. Back at the first one nothing is.
        git("rm", "-q", "--cached", "TauCeti/Sub/Ünï.lean")
        (tmp / "TauCeti/Sub/Ünï.lean").unlink()
        write("TauCeti/B.lean", owns("Other"))
        git("add", "TauCeti/B.lean")
        git("commit", "-qm", "two")
        two = git("rev-parse", "HEAD:TauCeti")
        done = lint(two)
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        self.assertIn("TauCeti.Foo.bar", done.stdout)
        self.assertIn("1 of 262 sources at the merge base were new here, 1 parsed", done.stdout)
        self.assertEqual(ownership(two), {"TauCeti.Other", *many})
        (cache / next(cache.glob(f"ownership-*-{one}.json")).name).unlink()
        self.assertIn("0 of 263 sources at the merge base were new here, 0 parsed", lint(one).stdout)

        # What the lint's own context knows is not parsed again.
        blobs = next(cache.glob("blobs-*.json"))
        parser = subprocess.check_output(
            [
                sys.executable,
                "-c",
                "import lean_source, pathlib; print(lean_source.ParsingContext(pathlib.Path('x')).parser)",
            ],
            cwd=SCRIPTS,
            text=True,
        ).strip()
        digest = hashlib.sha256(owns("Bar").encode()).hexdigest()
        entries = {"namespaces": {}, "ownership": {digest: [["TauCeti", "Seen"]]}}
        (tmp / "context.json").write_text(json.dumps({"version": 1, "parser": parser, "entries": entries}))
        blobs.unlink()
        next(cache.glob(f"ownership-*-{one}.json")).unlink()
        self.assertIn("263 of 263 sources at the merge base were new here, 262 parsed", lint(one).stdout)
        self.assertEqual(ownership(one), {"TauCeti.Seen", "TauCeti.Foo", *many})

        # A tree git does not know: every source is read, as before.
        done = lint("0" * 40)
        self.assertEqual(done.returncode, 1, done.stderr)
        self.assertIn("reading every source", done.stderr)

    def test_added_ownership_checks_only_the_changed_files_and_agrees_with_the_full_lint(self) -> None:
        import tauceti_tools

        SCRIPTS = Path(tauceti_tools.__file__).parent / "assets/scripts"
        tmp = Path(tempfile.mkdtemp(prefix="test-fv-dot-added-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        files = {
            "Mathlib/Foo.lean": "namespace Foo\nend Foo\n",
            # Unchanged D has a grandfathered finding that A's new `TauCeti.Foo` takes away.
            "D.lean": "module\nnamespace TauCeti\ntheorem Foo.qux (x : Foo) : True := trivial\nend TauCeti\n",
            "A.lean": "module\n",
        }
        for path, text in files.items():
            for tree in ("base/TauCeti", "TauCeti") if not path.startswith("Mathlib") else (".",):
                target = tmp / tree / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
        (tmp / "mods.txt").write_text("TauCeti.A\n")
        (tmp / "baseline.txt").write_text('TauCeti/D.lean\t["TauCeti.Foo.qux"]\n')
        common = [
            *("--baseline", tmp / "baseline.txt", "--mathlib-root", tmp / "Mathlib", "--source-root", tmp / "TauCeti"),
            *("--context-cache", tmp / "context.json", "--only-modules", tmp / "mods.txt"),
        ]

        def run(*cmd):
            return subprocess.run([sys.executable, *map(str, cmd)], capture_output=True, text=True)

        driver = ROOT / "leanmr/dot_notation_scoped.py"

        def both(a_text: str, added: list[list[str]]):
            (tmp / "TauCeti/A.lean").write_text(a_text)
            full = run(SCRIPTS / "lint-dot-notation.py", *common, "--base-source-root", tmp / "base/TauCeti")
            self.assertIn("alters which namespaces Tau Ceti owns; checking every file", full.stdout)
            scoped = run(
                driver,
                SCRIPTS,
                tmp / "cache",
                "manifest",
                "base",
                json.dumps(added),
                "--",
                *common,
                "--base-source-root",
                tmp / "TauCeti",
            )
            self.assertIn("added ownership only removes findings elsewhere", scoped.stdout, scoped.stderr)
            return full, scoped

        # A finding in the changed file survives an unrelated new type.
        full, scoped = both(
            "module\nnamespace TauCeti\nstructure Baz : Type where\ntheorem Foo.bar (x : Foo) : True := trivial\nend TauCeti\n",
            [["TauCeti", "Baz"]],
        )
        self.assertEqual((full.returncode, scoped.returncode), (1, 1), (full.stdout, full.stderr, scoped.stderr))
        self.assertIn("TauCeti.Foo.bar", scoped.stdout)
        # The current tree's ownership was computed, and not kept under the merge base's key.
        self.assertEqual(list((tmp / "cache").glob("ownership-*.json")), [])

        # The change's own type takes the finding away, here and in D.
        a_owns_foo = (
            "module\nnamespace TauCeti\nstructure Foo : Type where\n"
            "theorem Foo.bar (x : Foo) : True := trivial\nend TauCeti\n"
        )
        full, scoped = both(a_owns_foo, [["TauCeti", "Foo"]])
        self.assertEqual((full.returncode, scoped.returncode), (0, 0), (full.stdout, scoped.stdout))
        self.assertIn("1 ratchetable", full.stdout)  # D's entry went: a full run's business, not a failure

        # With the merge base's ownership cached, the unchanged D is not read at all.
        (tmp / "TauCeti/A.lean").write_text("module\n")
        warm = run(
            driver, SCRIPTS, tmp / "cache", "manifest", "base", "--", *common, "--base-source-root", tmp / "TauCeti"
        )
        self.assertEqual(warm.returncode, 0, warm.stdout + warm.stderr)
        (tmp / "TauCeti/D.lean").chmod(0)
        self.addCleanup((tmp / "TauCeti/D.lean").chmod, 0o644)
        (tmp / "TauCeti/A.lean").write_text(a_owns_foo)
        scoped = run(
            driver,
            SCRIPTS,
            tmp / "cache",
            "manifest",
            "base",
            json.dumps([["TauCeti", "Foo"]]),
            "--",
            *common,
            "--base-source-root",
            tmp / "TauCeti",
        )
        self.assertEqual(scoped.returncode, 0, scoped.stdout + scoped.stderr)

    def test_the_dot_notation_driver_runs_unless_the_change_takes_ownership_away(self) -> None:
        import tauceti_tools
        from tauceti_tools import local_scope

        SCRIPTS = Path(tauceti_tools.__file__).parent / "assets/scripts"

        root = self._git_project()
        (root / "lake-manifest.json").write_text("{}\n")
        subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)
        subprocess.run(["git", "-C", str(root), "commit", "-qm", "manifest"], check=True)
        head = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True
        ).stdout.strip()

        def command(text):
            (root / "TauCeti/B.lean").write_text(text)
            work = Path(tempfile.mkdtemp(dir=root))
            ctx = fast_verify.Context(
                root=root,
                policy="ordinary",
                selected={
                    "mode": "scoped",
                    "modules": ["TauCeti.B"],
                    "changed": ["TauCeti/B.lean"],
                    "merge_base": head,
                },
                official=SimpleNamespace(SCRIPTS=SCRIPTS, LEAN_ROOT="TauCeti", git=local_scope.git),
                env={},
                work=work,
            )
            cmd, tmp = fast_verify._dot_notation_command(ctx)
            if tmp is not None:
                tmp.cleanup()
            if "--" in cmd:
                sep = cmd.index("--")
                return Path(cmd[1]).name, json.loads(cmd[sep - 2]), json.loads(cmd[sep - 1])
            return Path(cmd[1]).name, None, None

        self.assertEqual(
            command("module\npublic import TauCeti.A\ntheorem t : True := trivial\n"),
            ("dot_notation_scoped.py", [], []),
        )
        self.assertEqual(
            command("module\nnamespace TauCeti\nstructure New : Type where\nend TauCeti\n"),
            ("dot_notation_scoped.py", [["TauCeti", "New"]], []),
        )
        # Ownership a change takes away can add findings in any file; without the cached Mathlib
        # namespace set to prove the dropped path inert, the official script checks them all.
        (root / "TauCeti/B.lean").write_text("module\nnamespace TauCeti\nstructure Old : Type where\nend TauCeti\n")
        subprocess.run(["git", "-C", str(root), "commit", "-qam", "Old"], check=True)
        head = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True
        ).stdout.strip()
        self.assertEqual(command("module\n"), ("lint-dot-notation.py", None, None))

    def test_an_inert_ownership_removal_stays_scoped_when_the_tail_is_not_a_mathlib_name(self) -> None:
        import hashlib
        import unicodedata

        import tauceti_tools
        from tauceti_tools import local_scope

        SCRIPTS = Path(tauceti_tools.__file__).parent / "assets/scripts"
        root = self._git_project()
        (root / "lake-manifest.json").write_text("{}\n")
        (root / "TauCeti/B.lean").write_text("module\nnamespace TauCeti\nstructure Old : Type where\nend TauCeti\n")
        subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)
        subprocess.run(["git", "-C", str(root), "commit", "-qm", "base owns TauCeti.Old"], check=True)
        head = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True
        ).stdout.strip()
        manifest_key = subprocess.run(
            ["git", "-C", str(root), "rev-parse", f"{head}:lake-manifest.json"],
            capture_output=True,
            text=True,
        ).stdout.strip()
        version = repr((sys.version_info[:2], unicodedata.unidata_version)).encode()
        digest = hashlib.sha256((SCRIPTS / "lean_source.py").read_bytes() + version).hexdigest()[:16]

        def driver_when_mathlib_names_are(names):
            cache = Path(tempfile.mkdtemp(prefix="test-fv-dot-names-"))
            self.addCleanup(shutil.rmtree, cache, True)
            store = cache / "leanmr/dot-notation"
            store.mkdir(parents=True)
            (store / f"namespaces-{digest}-{manifest_key}.json").write_text(json.dumps(sorted(names)))
            (root / "TauCeti/B.lean").write_text("module\n")  # drops ("TauCeti", "Old")
            work = Path(tempfile.mkdtemp(dir=root))
            ctx = fast_verify.Context(
                root=root,
                policy="ordinary",
                selected={
                    "mode": "scoped",
                    "modules": ["TauCeti.B"],
                    "changed": ["TauCeti/B.lean"],
                    "merge_base": head,
                },
                official=SimpleNamespace(SCRIPTS=SCRIPTS, LEAN_ROOT="TauCeti", git=local_scope.git),
                env={},
                work=work,
            )
            with patch.dict(os.environ, {"XDG_CACHE_HOME": str(cache)}):
                cmd, tmp = fast_verify._dot_notation_command(ctx)
            if tmp is not None:
                tmp.cleanup()
            return Path(cmd[1]).name

        # "Old" is not a Mathlib namespace name, so dropping TauCeti's ownership of it can create no
        # finding anywhere: the scoped driver still runs over only the changed files.
        self.assertEqual(driver_when_mathlib_names_are(["Finset", "Matrix"]), "dot_notation_scoped.py")
        # If the dropped path's tail *is* a Mathlib namespace name, the whole-tree lint is required.
        self.assertEqual(driver_when_mathlib_names_are(["Matrix", "Old"]), "lint-dot-notation.py")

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

        ltar_hash = expanded_cache.hashes(expanded_cache.native(project, base_env, tmp / "pool"), [ltar], tmp)[
            str(ltar)
        ]
        cache_dir = tmp / "cache"
        (cache_dir / "artifacts").mkdir(parents=True)
        shutil.copyfile(ltar, cache_dir / "artifacts" / f"{ltar_hash}.ltar")
        (cache_dir / "outputs/ro_fixture").mkdir(parents=True)
        (cache_dir / "outputs/ro_fixture" / f"{dep_hash}.json").write_text(
            json.dumps({"schemaVersion": expanded_cache.SCHEMA, "service": None, "data": f"{ltar_hash}.ltar"})
        )
        # Clean checkout build dir, then run `lake build` with _readonly_cache_env (LAKE_ARTIFACT_CACHE unset).
        shutil.rmtree(project / ".lake/build")
        ro_env = fast_verify._readonly_cache_env(
            {**base_env, "LAKE_CACHE_DIR": str(cache_dir), "LAKE_ARTIFACT_CACHE": "1"}
        )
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


class TestRemoteBuild(unittest.TestCase):
    """lake_build: a long build moves to the round's remote server; the verdict stays with the build here."""

    LAKE = """#!/bin/sh
[ "$LEANMR_LAKE" = real ] || exit 99
n=$(cat {tmp}/runs 2>/dev/null || echo 0); echo $((n + 1)) > {tmp}/runs
if [ $n = 0 ] && [ -n "$SLOW" ]; then sleep 300 & echo $! > {tmp}/child; wait; fi
exit ${{CODE:-0}}
"""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-remote-build-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        (self.tmp / "lake").write_text(self.LAKE.format(tmp=self.tmp))
        (self.tmp / "lake").chmod(0o755)
        self.asked: list[dict] = []
        self.reply: dict | Exception = {"ok": True, "built": 3, "installed": 3, "sent": 2}

    def build(self, engine: str = "remote", targets=("+T.A",), **env: str) -> tuple[int, str]:
        """The exit status of the build and what it printed."""
        import leanboost.session

        def rpc(session, req, timeout):
            if req["op"] == "ping":
                return {"ok": True, "engine": engine}
            self.asked.append(req)
            if isinstance(self.reply, Exception):
                raise self.reply
            return self.reply

        environ = {
            **os.environ,
            "PATH": f"{self.tmp}:{os.environ['PATH']}",
            "LEANMR_SESSION_DIR": str(self.tmp),
            "LEANMR_VERIFY_REMOTE_AFTER": "1",
            **env,
        }
        ctx = SimpleNamespace(merge_base="f" * 40)
        with (
            patch.object(leanboost.session, "session_rpc", rpc),
            patch.dict(os.environ, {"PATH": environ["PATH"]}),
            patch("sys.stdout", new_callable=io.StringIO) as out,
        ):
            try:
                fast_verify.lake_build(ctx, list(targets), environ)
                return 0, out.getvalue()
            except subprocess.CalledProcessError as error:
                return error.returncode, out.getvalue()

    def runs(self) -> int:
        return int((self.tmp / "runs").read_text())

    def test_a_short_build_stays_here(self) -> None:
        self.assertEqual(self.build()[0], 0)
        self.assertEqual((self.runs(), self.asked), (1, []))

    def test_a_short_failure_is_the_verdict(self) -> None:
        self.assertEqual(self.build(CODE="3")[0], 3)
        self.assertEqual((self.runs(), self.asked), (1, []))

    def test_a_build_goes_to_the_remote_first(self) -> None:
        for after in ("", "0"):
            (self.tmp / "runs").unlink(missing_ok=True)
            self.asked.clear()
            code, out = self.build(LEANMR_VERIFY_REMOTE_AFTER=after, CODE="1")
            self.assertEqual((code, self.runs(), len(self.asked)), (1, 1, 1))  # only the build that decides runs here
            self.assertIn("the remote server builds 1 module(s)", out)

    def test_a_long_build_moves_and_the_build_here_decides(self) -> None:
        code, out = self.build(SLOW="1", CODE="1")
        self.assertEqual(code, 1)  # the remote reported success
        self.assertEqual(self.runs(), 2)
        self.assertEqual((self.asked[0]["targets"], self.asked[0]["base"]), (["+T.A"], "f" * 40))
        self.assertIn("3 compiled, 2 already compiled here, 3 fetched", out)
        child = Path(f"/proc/{(self.tmp / 'child').read_text().strip()}/stat")
        deadline = time.monotonic() + 5
        with contextlib.suppress(OSError):  # reading the status of a process that is gone
            while ") Z " not in child.read_text():
                self.assertLess(time.monotonic(), deadline, "a process of the stopped build is still running")
                time.sleep(0.02)

    def test_a_remote_that_fails_leaves_the_build_here(self) -> None:
        for reply in ({"ok": False, "error": "no space"}, ConnectionError("gone")):
            (self.tmp / "runs").unlink(missing_ok=True)
            self.reply = reply
            code, out = self.build(SLOW="1")
            self.assertEqual((code, self.runs()), (0, 2))
            self.assertIn("building here", out)

    def test_only_a_remote_session_takes_builds(self) -> None:
        for env in ({"engine": "local"}, {"LEANMR_VERIFY_REMOTE_AFTER": "off"}, {"targets": ()}):
            (self.tmp / "runs").unlink(missing_ok=True)
            with patch.object(fast_verify.subprocess, "Popen", side_effect=AssertionError("not timed")):
                with patch.object(fast_verify.subprocess, "run") as run:
                    self.build(**env)
            run.assert_called_once()
        self.assertEqual(self.asked, [])


class TestRemoteLints(unittest.TestCase):
    """verify: with a remote server in the round, the style check and the environment linters run there."""

    SESSION = """import json, pathlib, sys, time
def session_rpc(session, req, timeout):
    if req["op"] == "ping":
        return {"ok": True, "engine": (session / "engine").read_text()}
    (session / "asked.json").write_text(json.dumps(req))
    if (session / "slow").exists():
        time.sleep(60)
    return json.loads((session / "reply.json").read_text())
"""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-remote-lints-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        (self.tmp / "src/leanboost").mkdir(parents=True)
        (self.tmp / "src/leanboost/__init__.py").write_text("")
        (self.tmp / "src/leanboost/session.py").write_text(self.SESSION)
        scripts = self.tmp / "scripts"
        scripts.mkdir()
        for name, text in {
            "lint-style.sh": '# like unrelated.py\n. "$S/helper.sh"; python3 "$S/lines.py"',
            "helper.sh": "true",
            "lines.py": "import shared",
            "shared.py": "",
            "local_lint.py": "",
            "LocalLint.lean": "-- unrelated.py",
            "unrelated.py": "",
        }.items():
            (scripts / name).write_text(text)
        (self.tmp / "modules.txt").write_text("T.A\n")
        self.engine("remote")
        self.reply(style=(0, "style there\n"), environment=(0, "linters there\n"))

    def engine(self, name: str) -> None:
        (self.tmp / "engine").write_text(name)

    def reply(self, **checks: tuple[int, str]) -> None:
        found = [{"name": n, "rc": rc, "seconds": 1.5, "output": out} for n, (rc, out) in checks.items()]
        (self.tmp / "reply.json").write_text(json.dumps({"ok": True, "rc": 0, **({"checks": found} if found else {})}))

    def verify(self, fails: str = "", **env: str) -> tuple[int, str, list[str]]:
        """The exit status, the output, and the phases that ran here."""
        import leanboost.session

        ran: list[str] = []

        def phase(name):
            def run(ctx, *_):
                ran.append(name)
                if name == fails:
                    while (self.tmp / "slow").exists() and not (self.tmp / "asked.json").exists():
                        time.sleep(0.02)
                    raise subprocess.CalledProcessError(7, name)
                return f"{name} here\n".encode(), b""

            return run

        ctx = SimpleNamespace(
            env={**os.environ, "PYTHONPATH": str(self.tmp / "src"), "LEANMR_SESSION_DIR": str(self.tmp), **env},
            official=SimpleNamespace(SCRIPTS=self.tmp / "scripts", Violation=type("Violation", (Exception,), {})),
            modules=["T.A"],
            merge_base="f" * 40,
            modules_file=self.tmp / "modules.txt",
            changed_paths_file=None,
            base_paths=None,
            build_scope=1,
            full_affected=1,
            build_waves=1,
        )
        names = ("sources", "build", "shims", "axioms", "module_system")
        captured = {"_style_captured": "style", "_dot_notation_captured": "dot", "_environment_captured": "environment"}
        stub = {}
        exec(self.SESSION, stub)
        out = io.TextIOWrapper(io.BytesIO(), encoding="utf-8", write_through=True)
        with (
            patch.multiple(fast_verify, **{n: phase(n) for n in names}, **{f: phase(n) for f, n in captured.items()}),
            patch.object(leanboost.session, "session_rpc", stub["session_rpc"]),
            patch("sys.stdout", out),
        ):
            code = fast_verify.verify(ctx)
        return code, out.buffer.getvalue().decode(), ran

    def test_both_run_there_after_the_build(self) -> None:
        code, out, ran = self.verify()
        self.assertEqual(code, 0, out)
        self.assertCountEqual(ran, ["sources", "build", "dot", "shims", "axioms", "module_system"])
        self.assertLess(out.index("style there"), out.index("dot here"))  # in the order of the phases
        self.assertLess(out.index("dot here"), out.index("linters there"))
        self.assertIn("style 1.5, dot-notation", out)
        asked = json.loads((self.tmp / "asked.json").read_text())
        self.assertEqual((asked["targets"], asked["base"]), (["+T.A"], "f" * 40))
        self.assertEqual(
            sorted(asked["checks"]["scripts"]),
            [
                "LocalLint.lean",
                "helper.sh",
                "leanmr-modules.txt",
                "lines.py",
                "lint-style.sh",
                "local_lint.py",
                "shared.py",
            ],
        )

    def test_a_finding_there_fails_the_verify(self) -> None:
        for finding in ("style", "environment"):
            self.reply(**{**{"style": (0, "fine\n"), "environment": (0, "fine\n")}, finding: (1, "bad thing\n")})
            code, out, _ = self.verify()
            self.assertEqual(code, 1)
            self.assertIn("bad thing", out)
            self.assertIn("FAIL (exit 1)", out)

    def test_they_run_here_without_a_usable_answer(self) -> None:
        self.reply()  # the build there failed
        code, out, ran = self.verify()
        self.assertEqual(code, 0, out)
        self.assertIn("running it here", out)
        self.assertLess({"style", "environment"}, set(ran))
        (self.tmp / "reply.json").write_text("no JSON")
        self.assertLess({"style", "environment"}, set(self.verify()[2]))
        (self.tmp / "asked.json").unlink()
        self.assertLess({"style", "environment"}, set(self.verify(LEANMR_VERIFY_REMOTE_AFTER="off")[2]))
        self.engine("local")
        self.assertLess({"style", "environment"}, set(self.verify()[2]))
        self.assertFalse((self.tmp / "asked.json").exists())

    def test_only_the_lint_without_a_verdict_runs_here(self) -> None:
        for rc in (None, 75, 127):
            self.reply(style=(0, "style there\n"), environment=(rc, "no lean\n"))
            code, out, ran = self.verify()
            self.assertEqual(code, 0, out)
            self.assertIn("environment", ran)
            self.assertNotIn("style", ran)
            self.assertIn("style there", out)
            self.assertIn("environment here", out)

    def test_a_failure_here_stops_the_lints_there(self) -> None:
        (self.tmp / "slow").write_text("")
        began = time.monotonic()
        code, _, ran = self.verify(fails="axioms")
        self.assertEqual(code, 7)
        self.assertNotIn("module_system", ran)
        self.assertLess(time.monotonic() - began, 20)


class TestInterfaceCutoff(unittest.TestCase):
    """_inert_cutoff: skip the importer closure only on a positive, error-free preserving verdict."""

    BASE = "module\n\npublic import Mathlib.Logic.Basic\n\ntheorem a : 1 = 1 := rfl\n"

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-inert-cutoff-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        (self.tmp / "TauCeti").mkdir()
        self.home = self.tmp / "home"
        self.home.mkdir()
        self.real_kill_switch_homes = fast_verify._kill_switch_homes
        homes = patch.object(fast_verify, "_kill_switch_homes", return_value=[str(self.home)])
        homes.start()
        self.addCleanup(homes.stop)

    def context(self, new_src: str, env: dict | None = None, deleted: list[str] | None = None):
        (self.tmp / "TauCeti/A.lean").write_text(new_src)
        base = {"base:TauCeti/A.lean": self.BASE.encode()}

        def git(root, *args):
            self.assertEqual(args[0], "show")
            return base[args[1]]

        selected = {"modules": ["TauCeti.A"], "changed": ["TauCeti/A.lean"], "merge_base": "base"}
        if deleted:
            selected["deleted"] = deleted
        ctx = fast_verify.Context(
            root=self.tmp,
            policy="ordinary",
            selected=selected,
            official=SimpleNamespace(LEAN_ROOT="TauCeti", git=git),
            env=env or {},
            work=self.tmp,
        )
        ctx.__dict__["base_paths"] = frozenset({"TauCeti/A.lean"})
        return ctx

    def run_cutoff(self, ctx) -> tuple[bool, str]:
        with patch("sys.stdout", new_callable=io.StringIO) as out:
            skip = fast_verify._inert_cutoff(ctx, ["TauCeti.A", "TauCeti.B", "TauCeti.C"])
        return skip, out.getvalue()

    def test_a_new_theorem_skips_the_importers(self) -> None:
        skip, log = self.run_cutoff(self.context(self.BASE + "\ntheorem b : 2 = 2 := rfl\n"))
        self.assertTrue(skip)
        self.assertIn("inert-cutoff: INERT -- skip ~2 importer module(s)", log)

    def test_interface_changes_build_the_closure(self) -> None:
        cases = {
            "public import": self.BASE.replace("\n\ntheorem", "\npublic import Mathlib.Order.Basic\n\ntheorem"),
            "modified instance": self.BASE + "\nnoncomputable instance : Inhabited Nat := ⟨0⟩\n",
            "attribute": self.BASE + "\n@[norm_cast] theorem b : 2 = 2 := rfl\n",
            "edited proof": self.BASE.replace(":= rfl", ":= by rfl"),
        }
        for name, src in cases.items():
            with self.subTest(name=name):
                skip, log = self.run_cutoff(self.context(src))
                self.assertFalse(skip)
                self.assertIn("inert-cutoff: non-inert", log)

    def test_a_deletion_builds_the_closure(self) -> None:
        skip, log = self.run_cutoff(self.context(self.BASE, deleted=["TauCeti.Gone"]))
        self.assertFalse(skip)
        self.assertIn("deletion of 1 module(s)", log)

    def test_shadow_mode_only_logs(self) -> None:
        ctx = self.context(self.BASE + "\ntheorem b : 2 = 2 := rfl\n", env={"LEANMR_VERIFY_INERT_CUTOFF": "shadow"})
        skip, log = self.run_cutoff(ctx)
        self.assertFalse(skip)
        self.assertIn("inert-cutoff(shadow): INERT -- would skip", log)

    def test_off_mode_and_kill_switch(self) -> None:
        new = self.BASE + "\ntheorem b : 2 = 2 := rfl\n"
        skip, log = self.run_cutoff(self.context(new, env={"LEANMR_VERIFY_INERT_CUTOFF": "off"}))
        self.assertEqual((skip, log), (False, ""))
        (self.home / ".leanmr-no-inert-cutoff").touch()
        skip, log = self.run_cutoff(self.context(new))
        self.assertEqual((skip, log), (False, ""))

    def test_the_kill_switch_is_read_from_the_login_home(self) -> None:
        # The verify run may get an isolated HOME; the operator touches the file in their login home.
        import pwd

        isolated = str(self.tmp / "isolated")
        with patch.dict(os.environ, {"HOME": isolated}):
            homes = self.real_kill_switch_homes()
        self.assertEqual(homes, [pwd.getpwuid(os.getuid()).pw_dir, isolated])

    def test_an_error_fails_closed(self) -> None:
        ctx = self.context(self.BASE + "\ntheorem b : 2 = 2 := rfl\n")
        ctx.official.git = lambda root, *args: (_ for _ in ()).throw(subprocess.CalledProcessError(128, "git"))
        skip, log = self.run_cutoff(ctx)
        self.assertFalse(skip)
        self.assertIn("inert-cutoff: skipped (CalledProcessError", log)


if __name__ == "__main__":
    unittest.main()
