#!/usr/bin/env python3
"""scripts/leanmr-roadmap reads a roadmap by outline, sections and grep; the roadmap prompt
points LeanMR rounds at it and keeps the read-in-full instruction otherwise."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

README = """# Roadmap: widgets

**Summary.** Widgets are built in two layers.

## How to read the build

Layer 0 first.

```lean
# not a heading inside a code block
```

## Layer 0: basics

### 0.1 Widget groups

Define `widgetGroup`. See also `frob`.

### 0.2 Frobnication

Prove `frob_le`, which needs §0.1.

## Layer 1: applications

### 1.1 Uses

Consume [Gadgets](../Gadgets/README.md) Layer 2.

## Scope and ownership

`frob_le` is owned here.
"""

STATUS = """<!--tauceti-status:v1 {"roadmap":"Widgets","to_sha":"abc1234def","ts":"2026-11-20T10:00:00Z"}-->
# Status: Widgets

<!--tauceti-coverage:v1 {"layers":[{"id":"Layer 0","state":"done"},{"id":"Layer 1","remaining":"the uses of 1.1","state":"partial"}],"readme_sha":"0000","roadmap":"Widgets","to_sha":"abc1234def"}-->
"""

SUGGESTED = """import Mathlib

/-- The widget group (README §0.1). -/
def widgetGroup (G : Type*) : Type* := G

/-- Frobnication is bounded (README §0.2). -/
theorem frob_le (n : ℕ) : n ≤ n := by
  sorry
"""


class TestLeanmrRoadmap(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanmr-roadmap-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.roadmaps = self.tmp / "TauCetiRoadmap"
        (self.roadmaps / "Widgets").mkdir(parents=True)
        (self.roadmaps / "Widgets/README.md").write_text(README)
        (self.roadmaps / "Widgets/Suggested.lean").write_text(SUGGESTED)
        (self.roadmaps / "Widgets/STATUS.md").write_text(STATUS)
        (self.roadmaps / "Gadgets/Sub").mkdir(parents=True)
        (self.roadmaps / "Gadgets/README.md").write_text("# Roadmap: gadgets\n\nGadgets.\n")
        (self.roadmaps / "Gadgets/Sub/README.md").write_text("# Roadmap: sub-gadgets\n\nSmall.\n")
        self.checkout = self.tmp / "TauCeti"
        (self.checkout / "TauCeti").mkdir(parents=True)
        (self.checkout / "TauCeti/Widget.lean").write_text(
            "module\n\nnamespace TauCeti\n\n@[simp] noncomputable def Widget.widgetGroup (G : Type) : Type := G\n"
        )
        git = ["git", "-C", str(self.checkout)]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "add", "-A"], check=True)
        subprocess.run([*git, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "init"], check=True)

    def run_tool(self, *args):
        env = dict(os.environ, XDG_CACHE_HOME=str(self.tmp / "cache"))
        return subprocess.run(
            [sys.executable, ROOT / "scripts/leanmr-roadmap", "--root", str(self.roadmaps), *args],
            capture_output=True,
            text=True,
            cwd=self.checkout,
            env=env,
        )

    def test_outline_lists_sections_targets_and_what_main_declares(self) -> None:
        out = self.run_tool("outline", "Widgets")
        self.assertEqual(out.returncode, 0, out.stderr)
        text = out.stdout
        self.assertIn("Opening: **Summary.** Widgets are built in two layers.", text)
        self.assertIn("Links to roadmaps: Gadgets", text)
        self.assertIn("2 declarations tagged with README sections; 1 names already declared", text)
        self.assertNotIn("not a heading", text)
        for line in ("0.1 Widget groups", "0.2 Frobnication", "Layer 1: applications", "Scope and ownership"):
            self.assertIn(line, text)
        self.assertIn("targets 1/1: +widgetGroup", text)
        self.assertIn("targets 0/1: frob_le", text)

    def test_outline_carries_the_status_assessment_per_layer(self) -> None:
        text = self.run_tool("outline", "Widgets").stdout
        self.assertIn("as of TauCeti abc1234, 2026-11-20: layers 1 done, 1 partial", text)
        self.assertIn("The README changed after that assessment", text)  # readme_sha differs
        lines = text.splitlines()
        layer0 = next(i for i, ln in enumerate(lines) if ln.strip().startswith("L0 "))
        self.assertEqual(lines[layer0 + 1].strip(), "[done]")
        layer1 = next(i for i, ln in enumerate(lines) if ln.strip().startswith("L1 "))
        self.assertEqual(lines[layer1 + 1].strip(), "[partial: remaining the uses of 1.1]")
        (self.roadmaps / "Widgets/STATUS.md").unlink()
        self.assertNotIn("STATUS.md", self.run_tool("outline", "Widgets").stdout)

    def test_show_by_id_words_index_and_lines(self) -> None:
        by_id = self.run_tool("show", "Widgets", "0.2").stdout
        self.assertIn("Prove `frob_le`", by_id)
        self.assertNotIn("Define `widgetGroup`", by_id)
        self.assertIn("theorem frob_le (n : ℕ) : n ≤ n := by", by_id)  # its Suggested.lean statement
        layer = self.run_tool("show", "Widgets", "L0", "--no-suggested").stdout  # a layer with its subsections
        self.assertEqual(layer, self.run_tool("show", "Widgets", "0", "--no-suggested").stdout)
        self.assertIn("Define `widgetGroup`", layer)
        self.assertIn("Prove `frob_le`", layer)
        self.assertNotIn("Consume [Gadgets]", layer)
        self.assertNotIn("Suggested.lean declarations", layer)
        self.assertIn("`frob_le` is owned here.", self.run_tool("show", "Widgets", "scope and own").stdout)
        self.assertIn("How to read the build", self.run_tool("show", "Widgets", "#2").stdout)
        self.assertIn("Summary", self.run_tool("show", "Widgets", "L1-3").stdout)
        ambiguous = self.run_tool("show", "Widgets", "widget")
        self.assertNotEqual(ambiguous.returncode, 0)
        self.assertIn("matches several sections", ambiguous.stderr)

    def test_grep_names_sections_and_areas_filters(self) -> None:
        out = self.run_tool("grep", "Widgets", "frob_le")
        self.assertEqual(out.returncode, 0)
        self.assertIn("0.2 L", out.stdout)
        self.assertIn("#8 L", out.stdout)  # Scope and ownership has no number; its outline index
        self.assertEqual(self.run_tool("grep", "Widgets", "nothing-here").returncode, 1)
        areas = self.run_tool("areas", "gadget").stdout
        self.assertIn("Gadgets/Sub", areas)
        self.assertNotIn("Widgets", areas)
        self.assertEqual(self.run_tool("outline", "Gadgets/Sub").returncode, 0)

    def test_depth_limits_the_outline(self) -> None:
        out = self.run_tool("outline", "Widgets", "--depth", "2").stdout
        self.assertIn("Layer 0: basics", out)
        self.assertNotIn("0.1 Widget groups", out)
        self.assertIn("deeper headings hidden", out)


class TestRoadmapPrompt(unittest.TestCase):
    def render(self, leanmr: bool) -> str:
        from prompt_wrapper_paths import CALL_SITES

        from tauceti_worker import agents

        sys.path.insert(0, str(Path(__file__).parent))
        subs = dict(CALL_SITES["roadmap.md"])
        with patch.dict(os.environ, {"TAUCETI_LEANMR": "1" if leanmr else "0"}):
            subs.update(agents.roadmap_reading("/state/refs/roadmap/TauCetiRoadmap"))
            return agents.fill_prompt(agents.HERE / "prompts" / "roadmap.md", **subs)

    def test_leanmr_rounds_read_by_outline_and_others_in_full(self) -> None:
        sys.path.insert(0, str(Path(__file__).parent))
        leanmr = self.render(True)
        self.assertIn('/leanmr-roadmap" --root "/state/refs/roadmap/TauCetiRoadmap" outline <roadmap>', leanmr)
        self.assertIn("Do not read the README whole", leanmr)
        self.assertNotIn("Read its `README.md` in full", leanmr)
        self.assertIn("outline` on the prerequisite roadmap", leanmr)
        self.assertIn('/leanmr-prs" area <roadmap>', leanmr)
        self.assertIn('/leanmr-prs" grep PATTERN', leanmr)
        self.assertNotIn("--limit 100 --json number,title,headRefName,body", leanmr)
        plain = self.render(False)
        self.assertIn("Read its `README.md` in full; it is definitive", plain)
        self.assertIn("Read the prerequisite roadmap's README,", plain)
        self.assertNotIn("leanmr-roadmap", plain)
        self.assertNotIn("leanmr-prs", plain)
        self.assertIn("gh pr list --repo TauCetiProject/TauCeti --state open --limit 100", plain)


if __name__ == "__main__":
    unittest.main()
