#!/usr/bin/env python3
"""scripts/leanmr-prs lists one roadmap's open and merged PRs, shows a PR, and searches every open
PR and the landed commits, fetching the open list once per cache period. `gh` is a scripted stand-in."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import json
import os
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def marker(focus: str, ident: str) -> str:
    return f'<!--tauceti-target:v1 {{"focus":"{focus}","id":"{ident}"}}-->'


OPEN = [
    dict(
        number=52517,
        title="feat: vertical polarization",
        createdAt="2026-12-03T10:00:00Z",
        labels=[{"name": "roadmap/GeometricQuantization"}, {"name": "awaiting-author"}],
        body="Adds `isRealPolarization_strongDualCotangentFiber`.\n" + marker("GeometricQuantization", "cotangent"),
    ),
    dict(
        number=52400,
        title="feat: Kähler polarization",
        createdAt="2026-12-01T10:00:00Z",
        labels=[],
        body="Unlabelled but marked.\n" + marker("GeometricQuantization", "kahler-polarization"),
    ),
    dict(
        number=52300,
        title="feat: theta sections",
        createdAt="2026-11-30T10:00:00Z",
        labels=[{"name": "roadmap/AbelianVarieties"}, {"name": "ready-to-merge"}],
        body="Uses the prequantum line.\n" + marker("AbelianVarieties", "theta"),
    ),
    dict(
        number=52200,
        title="feat: a loose PR",
        createdAt="2026-11-29T10:00:00Z",
        labels=[],
        body="Mentions isRealPolarization in passing.",
    ),
]
CLOSED = [
    dict(
        number=43339,
        title="[Merged by Bors] - feat: construct the exact prequantum line connection",
        closedAt="2026-11-23T08:00:00Z",
    ),
    dict(number=43400, title="feat: abandoned attempt", closedAt="2026-11-25T08:00:00Z"),
    dict(number=42906, title="[Merged by Bors] - feat: level-k theta sections", closedAt="2026-11-29T08:00:00Z"),
]
VIEW = dict(
    number=52517,
    title=OPEN[0]["title"],
    state="OPEN",
    body=OPEN[0]["body"],
    labels=OPEN[0]["labels"],
    createdAt=OPEN[0]["createdAt"],
    closedAt=None,
    files=[{"path": "TauCeti/Geometry/Symplectic/Polarization/Cotangent.lean", "additions": 324, "deletions": 0}],
)

FAKE_GH = textwrap.dedent("""\
    #!/usr/bin/env python3
    import json, os, sys
    a = sys.argv[1:]
    with open(os.environ["FAKE_GH_LOG"], "a") as log:
        log.write(" ".join(a) + "\\n")
    data = json.load(open(os.environ["FAKE_GH_DATA"]))
    if a[:2] == ["pr", "list"] and "open" in a:
        print(json.dumps(data["open"]))
    elif a[:2] == ["pr", "list"] and "closed" in a:
        label = a[a.index("--label") + 1]
        print(json.dumps(data["closed"] if label == "roadmap/GeometricQuantization" else []))
    elif a[:2] == ["pr", "view"]:
        print(json.dumps(data["view"]))
    else:
        sys.exit(1)
""")


class TestLeanmrPrs(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanmr-prs-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "bin").mkdir()
        gh = self.tmp / "bin" / "gh"
        gh.write_text(FAKE_GH)
        gh.chmod(0o755)
        (self.tmp / "data.json").write_text(json.dumps({"open": OPEN, "closed": CLOSED, "view": VIEW}))
        self.repo = self.tmp / "TauCeti"
        self.repo.mkdir()
        git = ["git", "-C", str(self.repo), "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run(
            [*git, "commit", "-q", "--allow-empty", "-m", "feat: real polarizations and isRealPolarization (#1663)"],
            check=True,
        )

    def run_tool(self, *args, **env):
        environ = dict(
            os.environ,
            PATH=f"{self.tmp / 'bin'}:{os.environ['PATH']}",
            XDG_CACHE_HOME=str(self.tmp / "cache"),
            FAKE_GH_LOG=str(self.tmp / "gh.log"),
            FAKE_GH_DATA=str(self.tmp / "data.json"),
            **env,
        )
        return subprocess.run(
            [sys.executable, ROOT / "scripts/leanmr-prs", *args],
            capture_output=True,
            text=True,
            cwd=self.repo,
            env=environ,
        )

    def gh_calls(self) -> list[str]:
        return (self.tmp / "gh.log").read_text().splitlines()

    def test_area_lists_the_roadmaps_open_prs_by_label_or_marker_and_its_merged_ones(self) -> None:
        out = self.run_tool("area", "GeometricQuantization")
        self.assertEqual(out.returncode, 0, out.stderr)
        text = out.stdout
        self.assertIn("4 open PRs in TauCetiProject/TauCeti; 2 for GeometricQuantization", text)
        self.assertIn("1 carry neither", text)
        self.assertRegex(text, r"#52517 .*awaiting-author +feat: vertical polarization  target cotangent")
        self.assertIn("feat: Kähler polarization  target kahler-polarization", text)  # by marker alone
        self.assertNotIn("theta sections", text.split("merged recently")[0])  # another roadmap's PR
        merged = text.split("merged recently")[1]
        self.assertLess(merged.index("#42906"), merged.index("#43339"))  # newest merge first
        self.assertIn("construct the exact prequantum line connection", merged)
        self.assertNotIn("[Merged by Bors]", merged)
        self.assertNotIn("abandoned attempt", merged)  # closed without merging

    def test_the_open_list_is_fetched_once_per_cache_period(self) -> None:
        self.run_tool("area", "GeometricQuantization")
        self.run_tool("grep", "polariz")
        self.assertEqual(sum("--state open" in c for c in self.gh_calls()), 1)
        self.run_tool("grep", "polariz", LEANMR_PRS_TTL="0")
        self.assertEqual(sum("--state open" in c for c in self.gh_calls()), 2)

    def test_grep_searches_every_open_pr_and_the_landed_commits(self) -> None:
        out = self.run_tool("grep", "isRealPolarization")
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn("#52517", out.stdout)
        self.assertIn("#52200", out.stdout)  # no label, no marker: still searched
        self.assertIn("[GeometricQuantization] feat: vertical polarization", out.stdout)
        self.assertIn("2 of 4 open PRs match.", out.stdout)
        self.assertIn("feat: real polarizations and isRealPolarization (#1663)", out.stdout)
        self.assertEqual(self.run_tool("grep", "nothing-like-this").returncode, 1)

    def test_show_prints_the_description_and_files(self) -> None:
        out = self.run_tool("show", "#52517").stdout
        self.assertIn("===== #52517 awaiting-author, roadmap GeometricQuantization: feat: vertical polarization", out)
        self.assertIn("Adds `isRealPolarization_strongDualCotangentFiber`.", out)
        self.assertIn("TauCeti/Geometry/Symplectic/Polarization/Cotangent.lean +324 -0", out)


if __name__ == "__main__":
    unittest.main()
