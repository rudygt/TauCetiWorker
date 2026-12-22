#!/usr/bin/env python3
"""$TAUCETI_FIX_<PROVIDER>_MODEL/_EFFORT: fix and fix-ci rounds run another model than the loop authors with."""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import contextlib
import os
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
from tauceti_worker import work_units
from tauceti_worker.agents import resolve_authoring_profile

FIX = {"TAUCETI_FIX_CLAUDE_MODEL": "claude-sonnet-5-6", "TAUCETI_FIX_CLAUDE_EFFORT": "high"}


def options(provider="claude", model="claude-opus-5-6", effort="medium"):
    return work_units.RoundOpts(
        only=[],
        agent=provider,
        work_model=provider,
        sandbox_host=True,
        dry_run=False,
        authoring_profile=resolve_authoring_profile(provider, cli_model=model, cli_effort=effort),
    )


class FixRoundModel(unittest.TestCase):
    def staged(self, stage, env, opts=None):
        with patch.dict(os.environ, env):
            profile = work_units._fix_round_opts(stage, opts or options()).authoring_profile
        return profile.model, profile.effort

    def test_only_fix_rounds_change(self):
        for stage in ("fix", "fix-ci"):
            self.assertEqual(self.staged(stage, FIX), ("claude-sonnet-5-6", "high"))
        for stage in ("roadmap", "rebase", "bump", "lint-repair", "overlap-fix", "progress", "review"):
            self.assertEqual(self.staged(stage, FIX), ("claude-opus-5-6", "medium"))

    def test_the_round_options_are_left_for_later_stages(self):
        opts = options()
        self.staged("fix", FIX, opts)
        self.assertEqual(opts.authoring_profile.model, "claude-opus-5-6")
        self.assertIs(work_units._fix_round_opts("fix", opts), opts)

    def test_either_half_may_be_set(self):
        self.assertEqual(
            self.staged("fix", {"TAUCETI_FIX_CLAUDE_MODEL": "claude-sonnet-5-6"}), ("claude-sonnet-5-6", "medium")
        )
        self.assertEqual(self.staged("fix", {"TAUCETI_FIX_CLAUDE_EFFORT": "high"}), ("claude-opus-5-6", "high"))

    def test_another_provider_is_unaffected(self):
        self.assertEqual(
            self.staged("fix", FIX, options("codex", "gpt-6.3-astra", "medium")), ("gpt-6.3-astra", "medium")
        )

    def test_an_effort_keeps_the_default_codex_fallback(self):
        opts = options("codex", None, None)
        with patch.dict(os.environ, {"TAUCETI_FIX_CODEX_EFFORT": "low"}):
            staged = work_units._fix_round_opts("fix", opts)
        self.assertIsNotNone(opts.authoring_profile.fallback_model)
        self.assertEqual(staged.authoring_profile.fallback_model, opts.authoring_profile.fallback_model)

    def test_dispatch_hands_the_stage_its_own_model(self):
        seen = {}

        def run(stage, fn, w, sv, c, opts, bubble):
            seen[stage] = opts.authoring_profile.model
            return 1

        opts = options()
        worker = SimpleNamespace(cfg=SimpleNamespace(wid="w", logdir=None, checkout=None), counters=None)
        with (
            patch.dict(os.environ, FIX),
            patch.multiple(
                work_units,
                _run_github_stage=run,
                _still_actionable=lambda *a, **k: None,
                _build_cache_deferral=lambda *a: None,
                _check_stage_read_quota=lambda *a: None,
                _progress_snapshot=lambda *a: None,
                _host_agent_binary=lambda *a: None,
                log_round_file_changes=lambda *a: None,
                report_runtime=lambda *a, **k: None,
                roadmap_round_target=lambda *a: "roadmap",
            ),
            patch("tauceti_worker.activity.select", lambda *a: None),
            patch("tauceti_worker.fleet_capacity.admission_unit", lambda *a: contextlib.nullcontext()),
            patch("tauceti_worker.claude_api.api_context", lambda *a, **k: contextlib.nullcontext()),
        ):
            for stage in ("fix", "fix-ci", "roadmap"):
                c = work_units.Candidate(pr=0, head="0" * 40, reason="test")
                work_units.dispatch(stage, worker, SimpleNamespace(open_prs=[]), c, opts)
        self.assertEqual(
            seen, {"fix": "claude-sonnet-5-6", "fix-ci": "claude-sonnet-5-6", "roadmap": "claude-opus-5-6"}
        )


if __name__ == "__main__":
    unittest.main()
