#!/usr/bin/env python3
"""A Claude round whose OAuth token is revoked mid-turn resumes its session instead of losing the work.

Claude Code gives up after two 401 retries ("Failed to authenticate: OAuth token revoked") and exits
with the round's edits uncommitted; the next round's checkout discards them. The usual cause is another
client of the operator's account refreshing it, which also writes the successor token to the operator's
credential file. Pinned here:

  1. When the operator's file holds a new token, the worker mirrors it and resumes the same session.
  2. When it does not (a logout, not a refresh), the round fails as before, without a resume.
  3. Other failures and API billing never resume.
"""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import json
import os
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tauceti_worker import agents

FAKE_CLAUDE = r"""
import json, os, sys
from pathlib import Path
args = sys.argv[1:]
with open(os.environ["FAKE_CALLS"], "a") as calls:
    calls.write(json.dumps(args) + "\n")
def emit(event):
    print(json.dumps(event), flush=True)
emit({"type": "system", "subtype": "init", "session_id": "sess-1", "model": "fixture"})
if "--resume" in args:
    token = json.loads(Path(os.environ["FAKE_ISO"]).read_text())["claudeAiOauth"]["accessToken"]
    ok = args[args.index("--resume") + 1] == "sess-1" and token == "NEW"
    emit({"type": "result", "subtype": "success", "is_error": not ok, "result": "done" if ok else "bad resume",
          "num_turns": 1})
    sys.exit(0 if ok else 1)
failure = os.environ["FAKE_FAILURE"]
if failure == "revoked":
    if os.environ.get("FAKE_REFRESH") == "1":  # another client refreshes the operator's account
        Path(os.environ["FAKE_SOURCE"]).write_text(json.dumps(
            {"claudeAiOauth": {"accessToken": "NEW", "expiresAt": 9999999999999, "refreshToken": "R"}}))
    for attempt in (1, 2):
        emit({"type": "system", "subtype": "api_retry", "attempt": attempt, "max_retries": 10,
              "retry_delay_ms": 600, "error": "authentication_failed", "error_status": 401})
    emit({"type": "result", "subtype": "success", "is_error": True, "num_turns": 26, "api_error_status": 401,
          "result": "Failed to authenticate: OAuth token revoked. Please log in again or contact your administrator."})
else:
    emit({"type": "result", "subtype": "success", "is_error": True, "num_turns": 3, "api_error_status": 529,
          "result": "API Error: 529 Overloaded"})
sys.exit(1)
"""


class ClaudeAuthResume(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        source, iso = self.root / "real/.claude", self.root / "iso/.claude"
        source.mkdir(parents=True)
        iso.mkdir(parents=True)
        (iso / ".tauceti-creds-source").write_text(str(source))
        block = {"claudeAiOauth": {"accessToken": "OLD", "expiresAt": 1000, "refreshToken": "R"}}
        (source / ".credentials.json").write_text(json.dumps(block))
        (iso / ".credentials.json").write_text(json.dumps(block))
        self.fake = self.root / "claude.py"
        self.fake.write_text(FAKE_CLAUDE)
        self.calls = self.root / "calls"
        self.cfg = types.SimpleNamespace(home=self.root / "iso")
        self.env = {
            "CLAUDE_CONFIG_DIR": str(iso),  # claude_dir(cfg.home) resolves to the isolated copy
            "FAKE_CALLS": str(self.calls),
            "FAKE_ISO": str(iso / ".credentials.json"),
            "FAKE_SOURCE": str(source / ".credentials.json"),
        }
        self.logs = []

    def run_round(self, failure, refresh=True, **extra):
        profile = agents.AuthoringProfile("claude", "fixture", None, "fixture", "fixture")

        def argv(prompt, _profile, prompt_on_stdin=False):
            return [sys.executable, str(self.fake), prompt], dict(os.environ)

        env = {**self.env, "FAKE_FAILURE": failure, "FAKE_REFRESH": "1" if refresh else "0", **extra}
        with (
            patch.dict(os.environ, env),
            patch.object(agents, "host_agent_argv", side_effect=argv),
            patch.object(agents, "log", side_effect=self.logs.append),
            patch.object(agents, "CLAUDE_AUTH_WAIT_SECONDS", 0.0),
            patch("tauceti_worker.round_storage.start", return_value=None),
        ):
            rc = agents.run_agent_host(
                self.root, "fix it", profile, self.root / "logs", quota_cfg=self.cfg, host_caches=False
            )
        calls = [json.loads(line) for line in self.calls.read_text().splitlines()]
        return rc, calls

    def test_a_refreshed_token_resumes_the_same_session(self):
        rc, calls = self.run_round("revoked")
        self.assertEqual(rc, 0)
        self.assertEqual(len(calls), 2)
        self.assertNotIn("--resume", calls[0])
        self.assertEqual(calls[1][-2:], ["--resume", "sess-1"])
        self.assertIn("another client refreshed it", calls[1][0])
        self.assertTrue(any("resuming session sess-1" in line for line in self.logs))

    def test_a_token_the_operator_still_holds_is_not_resumed(self):
        rc, calls = self.run_round("revoked", refresh=False)
        self.assertEqual((rc, len(calls)), (1, 1))
        self.assertTrue(any("no new token arrived" in line for line in self.logs))

    def test_other_failures_and_api_billing_never_resume(self):
        rc, calls = self.run_round("overloaded")
        self.assertEqual((rc, len(calls)), (1, 1))
        self.calls.unlink()
        rc, calls = self.run_round("revoked", TAUCETI_CLAUDE_BILLING="api")
        self.assertEqual((rc, len(calls)), (1, 1))


if __name__ == "__main__":
    unittest.main()
