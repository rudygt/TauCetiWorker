#!/usr/bin/env python3
"""Tests for the unchanged-HEAD expanded_cache fast path (TAUCETI_LEANMR=1)."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tauceti_worker import expanded_cache


class TestExpandedCacheFastpath(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-fastpath-"))
        self.repo = self.tmp / "TauCeti"
        self.repo.mkdir()
        self.pool = self.tmp / "pool"
        self.private = self.tmp / "private"
        (self.private / "outputs/TauCeti").mkdir(parents=True)
        (self.private / "outputs/TauCeti/abc.json").write_text('{"data":{}}\n')

        self._git("init", "-q")
        self._git("config", "user.email", "test@example.com")
        self._git("config", "user.name", "Test")
        (self.repo / ".gitignore").write_text(".lake/\n")
        (self.repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
        (self.repo / "lake-manifest.json").write_text('{"version": 1}\n')
        self._git("add", ".")
        self._git("commit", "-qm", "init")
        self.head = self._git("rev-parse", "HEAD")
        (self.pool / "revisions/TauCeti").mkdir(parents=True)
        (self.pool / "revisions/TauCeti" / f"{self.head}.jsonl").write_text("{}\n")

        self.base_env = {
            "TAUCETI_LEANMR": "1",
            "TAUCETI_BUILD_CACHE_ROOT": str(self.pool),
            "LAKE_CACHE_DIR": str(self.private),
            "TAUCETI_SHARED_MATHLIB_VIEW": '["bwrap", "--entry", "v1"]',
        }

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def test_hit_and_all_invalidations(self) -> None:
        # Before recording, fast-path misses
        env = dict(self.base_env)
        self.assertFalse(expanded_cache.try_fastpath(self.repo, env, now=1000.0))

        # PR cache miss must NOT record a receipt
        miss_env = {**self.base_env, "TAUCETI_PR_CACHE_INSTALLED": "1", "TAUCETI_PR_CACHE_MISS": "1"}
        expanded_cache.record_fastpath(self.repo, miss_env, report={"hits": 100}, now=1000.0)
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1005.0))

        # Clean preparation records receipt -> next round hits and restores TAUCETI_PR_CACHE_INSTALLED
        rec_env = {**self.base_env, "TAUCETI_PR_CACHE_INSTALLED": "1"}
        expanded_cache.record_fastpath(self.repo, rec_env, report={"hits": 53000, "expanded": 512}, now=1000.0)
        hit_env = dict(self.base_env)
        rep: dict = {}
        self.assertTrue(expanded_cache.try_fastpath(self.repo, hit_env, report=rep, now=1050.0))
        self.assertEqual(hit_env.get("TAUCETI_PR_CACHE_INSTALLED"), "1")
        self.assertTrue(rep.get("fastpath"))
        self.assertEqual(rep.get("hits"), 53512)

        # Opt-outs disable fast-path
        self.assertFalse(expanded_cache.try_fastpath(self.repo, {**self.base_env, "TAUCETI_LEANMR": "0"}, now=1050.0))
        self.assertFalse(
            expanded_cache.try_fastpath(self.repo, {**self.base_env, "TAUCETI_CACHE_FASTPATH": "0"}, now=1050.0)
        )

        # TTL expiry invalidates
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1000.0 + 3601.0))

        # Mathlib view change invalidates (fallback when view.json is absent)
        self.assertFalse(
            expanded_cache.try_fastpath(
                self.repo, {**self.base_env, "TAUCETI_SHARED_MATHLIB_VIEW": '["bwrap", "--entry", "v2"]'}, now=1050.0
            )
        )

        # Shared Mathlib view.json: rotating per-round bwrap overlay generation UUID still HITS,
        # while changing the immutable (layout, key, rev) or dropping TAUCETI_SHARED_MATHLIB_VIEW invalidates.
        view_json = self.repo / ".lake/tauceti-mathlib/view.json"
        view_json.parent.mkdir(parents=True, exist_ok=True)
        view_json.write_text('{"layout":"/pool/v4","key":"entry-aaa","rev":"rev1","generation":"gen-1"}\n')
        gen1_env = {**rec_env, "TAUCETI_SHARED_MATHLIB_VIEW": '["bwrap","--overlay","gen-1/upper"]'}
        gen2_env = {**self.base_env, "TAUCETI_SHARED_MATHLIB_VIEW": '["bwrap","--overlay","gen-2/upper"]'}
        expanded_cache.record_fastpath(self.repo, gen1_env, report={"hits": 53512}, now=1060.0)
        view_json.write_text('{"layout":"/pool/v4","key":"entry-aaa","rev":"rev1","generation":"gen-2"}\n')
        self.assertTrue(expanded_cache.try_fastpath(self.repo, dict(gen2_env), now=1070.0))
        view_json.write_text('{"layout":"/pool/v4","key":"entry-bbb","rev":"rev1","generation":"gen-2"}\n')
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(gen2_env), now=1070.0))
        view_json.write_text('{"layout":"/pool/v4","key":"entry-aaa","rev":"rev1","generation":"gen-2"}\n')
        no_view_env = {k: v for k, v in self.base_env.items() if k != "TAUCETI_SHARED_MATHLIB_VIEW"}
        self.assertFalse(expanded_cache.try_fastpath(self.repo, no_view_env, now=1070.0))
        view_json.unlink()
        expanded_cache.record_fastpath(self.repo, rec_env, report={"hits": 53512}, now=1000.0)

        # Dirty working tree invalidates
        (self.repo / "dirty.lean").write_text("theorem x : True := trivial\n")
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1050.0))
        (self.repo / "dirty.lean").unlink()
        self.assertTrue(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1050.0))

        # canonical_store rejected.list update invalidates
        rej = self.pool / "canonical-v1/rejected.list"
        rej.parent.mkdir(parents=True, exist_ok=True)
        rej.write_text("1:2:3:4\n")
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1050.0))
        rej.unlink()
        self.assertTrue(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1050.0))

        # New HEAD commit invalidates (even if rev map exists for new HEAD)
        (self.repo / "new.lean").write_text("-- new\n")
        self._git("add", "new.lean")
        self._git("commit", "-qm", "second")
        new_head = self._git("rev-parse", "HEAD")
        (self.pool / "revisions/TauCeti" / f"{new_head}.jsonl").write_text("{}\n")
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1050.0))

        # Recording for new HEAD hits, then emptying outputs/TauCeti invalidates
        expanded_cache.record_fastpath(self.repo, rec_env, report={"hits": 53512}, now=1100.0)
        self.assertTrue(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1105.0))
        (self.private / "outputs/TauCeti/abc.json").unlink()
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1105.0))

    def test_receipt_waits_for_the_background_expansion(self) -> None:
        """A preparation that left archives expanding while the agent works earns its receipt only when
        that expansion completes, and the receipt names the commit prepared, not the agent's."""
        rec_env = {**self.base_env, "TAUCETI_PR_CACHE_INSTALLED": "1"}
        release = threading.Event()
        expanded_cache._start_background(lambda: release.wait(30))
        self.addCleanup(expanded_cache.join_background)
        self.addCleanup(release.set)
        expanded_cache.record_fastpath(self.repo, rec_env, report={"hits": 10}, now=1000.0)
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1005.0))
        (self.repo / "agent.lean").write_text("-- the agent's work\n")
        self._git("add", "agent.lean")
        self._git("commit", "-qm", "agent")
        release.set()
        expanded_cache.join_background()
        self._git("reset", "-q", "--hard", self.head)  # the next round starts from the prepared commit
        self.assertTrue(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1010.0))

        receipt = next((self.pool / "status").glob("fastpath-*.json"))
        receipt.unlink()

        def fail():
            raise RuntimeError("helper crashed")

        expanded_cache._start_background(fail)
        expanded_cache.record_fastpath(self.repo, rec_env, report={"hits": 10}, now=1020.0)
        expanded_cache.join_background()
        self.assertFalse(receipt.exists())
        self.assertFalse(expanded_cache.try_fastpath(self.repo, dict(self.base_env), now=1025.0))


if __name__ == "__main__":
    unittest.main()
