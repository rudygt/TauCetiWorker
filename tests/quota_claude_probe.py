#!/usr/bin/env python3
"""The opt-in usage probe: a setup-token's usage, read from one minimal Claude request.

The usage endpoint answers a `claude setup-token` token with HTTP 403 (it lacks user:profile), but every
model response states the session and weekly windows. A fake `claude` records what it was asked and with
which environment. Dependency-free; no network.
"""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import json
import os
import shlex
import sys
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
from tauceti_worker import quota as quota_module

fails = 0


def check(name, got, want):
    global fails
    ok = got == want
    print(f"[{'OK ' if ok else 'XX '}] {name}: got={got!r} want={want!r}")
    fails += not ok


TOKEN = "setup-token-for-test"
FAKE = """
import json, os, sys
out = os.environ["PROBE_TEST_DIR"]
with open(out + "/calls", "a") as f:
    f.write(json.dumps({"argv": sys.argv[1:], "stdin": sys.stdin.read(), "env": dict(os.environ)}) + "\\n")
sys.stdout.write(open(out + "/answer").read())
sys.exit(int(open(out + "/rc").read()))
"""


def windows(five=0.16, seven=0.05, five_left=3600):
    now = time.time()
    return {
        "five_hour": {"utilization": five, "resetsAt": int(now + five_left), "status": "allowed"},
        "seven_day": {"utilization": seven, "resetsAt": int(now + 4 * 86400), "status": "allowed"},
    }


class Box:
    """One worker home whose only credential is a setup-token, a fake `claude`, and a counted endpoint."""

    def __init__(self, answer=None, rc=0, code=403, env=None, scopes=None):
        self.root = Path(tempfile.mkdtemp(prefix="tauceti-quota-probe-"))
        self.claude = self.root / "claude"
        self.claude.mkdir()
        (self.claude / ".credentials.json").write_text(
            json.dumps({"claudeAiOauth": {"accessToken": TOKEN, **({"scopes": scopes} if scopes else {})}})
        )
        (self.root / "fake.py").write_text(FAKE)
        self.answer(windows() if answer is None else answer, rc)
        self.cfg = SimpleNamespace(
            home=self.root, state=self.root / "state" / "worker1", wid="worker1", quota_cache=self.root / "cache"
        )
        self.cfg.state.mkdir(parents=True)
        self.code, self.asked = code, 0
        self.env = {"TAUCETI_CLAUDE_USAGE_PROBE": "1", **(env or {})}

    def answer(self, value, rc=0):
        text = value
        if not isinstance(value, str):
            event = {"type": "rate_limit_event", "rate_limit_info": {"status": "allowed", "unifiedWindows": value}}
            text = "not json\n" + json.dumps(event) + "\n" + json.dumps({"type": "result", "result": "OK"}) + "\n"
        (self.root / "answer").write_text(text)
        (self.root / "rc").write_text(str(rc))

    def calls(self):
        path = self.root / "calls"
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def endpoint(self, *_args, **_kwargs):
        self.asked += 1
        return quota_module._usage_response(self.code, {}, {})

    def read(self, *, renew=True, command=None, forget=True):
        """One `Quota.claude()` read, as a new process would make it unless `forget` is off."""
        if forget:
            quota_module._CLAUDE_PROBES.clear()
            quota_module._COOLDOWNS.clear()
        base = {k: v for k, v in os.environ.items() if not k.startswith(("TAUCETI_CLAUDE", "CLAUDE_CODE_OAUTH"))}
        env = {**base, "CLAUDE_CONFIG_DIR": str(self.claude), "PROBE_TEST_DIR": str(self.root), **self.env}
        with (
            patch.dict(os.environ, env, clear=True),
            patch.object(quota_module, "_http_get_json", self.endpoint),
            patch.object(quota_module, "_claude_keychain_creds", lambda: None),
            patch.object(
                quota_module, "CLAUDE_CMD", command or shlex.join([sys.executable, str(self.root / "fake.py")])
            ),
        ):
            return quota_module.Quota(self.cfg).claude(refresh=True, renew=renew)


# The reading, and that it is shared.
box = Box()
prov = box.read()
check("a refused setup-token is paced from the probe", (prov.available, prov.error), (True, None))
check("both windows are read", [round(w.used, 6) for w in prov.windows], [16.0, 5.0])
check("one request", len(box.calls()), 1)
check("a second read reuses the stored reading", box.read().available, True)
check("without another request", len(box.calls()), 1)
check("status shows the stored reading too", box.read(renew=False).available, True)

# What the request carries.
secret = {"ANTHROPIC_API_KEY": "k", "ANTHROPIC_BASE_URL": "u", "CLAUDE_CODE_USE_BEDROCK": "1", "CLAUDECODE": "1"}
box = Box(env=secret)
box.read()
call = box.calls()[0]
check("it authenticates with the agents' token", call["env"].get("CLAUDE_CODE_OAUTH_TOKEN"), TOKEN)
check("no API settings reach it", sorted(set(secret) & set(call["env"])), [])
check("nor the operator's Claude configuration", call["env"]["CLAUDE_CONFIG_DIR"] == str(box.claude), False)
check("the token is not on the command line", any(TOKEN in arg for arg in call["argv"]), False)
check("it is given no tools", call["argv"][call["argv"].index("--tools") + 1], "")
check("its private directory is removed", Path(call["env"]["CLAUDE_CONFIG_DIR"]).exists(), False)

# When it must not spend.
box = Box()
prov = box.read(renew=False)
check("an inspection never probes", (len(box.calls()), prov.error), (0, "claude usage HTTP 403"))
for name, env in {
    "off by default": {"TAUCETI_CLAUDE_USAGE_PROBE": ""},
    "off with API billing": {"TAUCETI_CLAUDE_BILLING": "api"},
}.items():
    box = Box(env=env)
    check(name, (box.read().available, len(box.calls())), (False, 0))
for code in (401, 429, 500):
    box = Box(code=code)
    check(f"HTTP {code} is not a scope refusal", (box.read().available, len(box.calls())), (False, 0))

# The endpoint rate-limits a token it keeps refusing, which must not stop the probe.
box = Box()
box.read()
asked = box.asked
box.code = 429
with (
    patch.object(quota_module, "CLAUDE_USAGE_REFRESH_S", 0),
    patch.object(quota_module, "CLAUDE_USAGE_PROBE_INTERVAL_S", 0),
):
    check(
        "a refused token is probed again when its reading is old", (box.read().available, len(box.calls())), (True, 2)
    )
    box.answer("")
    check("a failed probe leaves the stored reading", (box.read().available, len(box.calls())), (True, 3))
check("without asking the endpoint again", box.asked, asked)
with (
    patch.object(quota_module, "CLAUDE_USAGE_FORBIDDEN_S", 0),
    patch.object(quota_module, "CLAUDE_USAGE_REFRESH_S", 0),
):
    box.code = 200
    box.read()
check("until the refusal is a day old", box.asked > asked, True)

# Recorded scopes settle it without a request to the endpoint, even one that would be rate-limited.
box = Box(code=429, scopes=["user:inference"])
check("an inference-only token is probed at once", (box.read().available, len(box.calls()), box.asked), (True, 1, 0))
box = Box(code=429, scopes=["user:profile", "user:inference"])
check("a full login still asks the endpoint", (box.read().available, len(box.calls()), box.asked), (False, 0, 1))
box = Box(code=403, scopes=["user:inference"], env={"TAUCETI_CLAUDE_USAGE_PROBE": ""})
check(
    "recorded scopes change nothing without the probe",
    (box.read().available, len(box.calls()), box.asked),
    (False, 0, 1),
)

# At or over the limit.
box = Box(answer=windows(five=1.0), rc=1)
prov = box.read()
check("a request refused at the limit still states the windows", (prov.available, prov.error), (False, None))
check("and it blocks until they reset", (prov.next_eligible or 0) > time.time(), True)
box.read()
check("an exhausted reading is reused, not probed again", len(box.calls()), 1)

# Failures leave Claude unavailable and are not retried at once.
for name, answer in {
    "no output": "",
    "one window missing": {"five_hour": windows()["five_hour"]},
    "an elapsed window": windows(five_left=-5),
    "windows not an object": [1],
}.items():
    box = Box(answer=answer)
    first, second = box.read(), box.read()
    refused = [(p.error or "").startswith("claude usage HTTP 403") for p in (first, second)]
    check(f"{name}: unavailable", (first.available, second.available, refused), (False, False, [True, True]))
    check(f"{name}: one request per interval, across processes", len(box.calls()), 1)
box.answer(windows())
with patch.object(quota_module, "CLAUDE_USAGE_PROBE_INTERVAL_S", 0):
    check("a later probe recovers", (box.read().available, len(box.calls())), (True, 2))
box = Box()
check("a missing claude is an unavailable provider", box.read(command="/nonexistent/claude").available, False)
box = Box()
slow = shlex.join([sys.executable, "-c", "import time; time.sleep(30)"])
with patch.object(quota_module, "CLAUDE_USAGE_PROBE_TIMEOUT_S", 0.3):
    started = time.monotonic()
    prov = box.read(command=slow)
check("a hung claude times out", (prov.available, time.monotonic() - started < 10), (False, True))
box = Box(answer="")
with patch.object(quota_module, "_write_json_atomic", side_effect=OSError("read-only")):
    box.read()
    box.read(forget=False)
check("the interval holds in-process when no marker can be written", len(box.calls()), 1)

print(f"\n{'PASS' if not fails else f'FAIL ({fails})'}")
sys.exit(1 if fails else 0)
