#!/usr/bin/env python3
"""Render engine_race.py records as Markdown tables.

usage: engine_race_report.py RESULTS_DIR   (reads every *.jsonl in it)
"""

from __future__ import annotations

import json
import sys
from collections import defaultdict
from pathlib import Path

CONFIGS = [("lake", False), ("lake", True), ("beam", False), ("beam", True), ("fork", False), ("fork", True)]
SCENARIOS = {
    "cold": "1. Cold: nothing running to first complete verdict (s)",
    "unchanged": "2. Re-check, file unchanged (s)",
    "good": "3. Good edit appended at the end (s)",
    "bad": "4. Bad edit at the end (s)",
    "top": "5. Edit near the top of the body (s)",
}


def label(arm: str, native: bool) -> str:
    return f"{arm}{' + native' if native else ''}"


def short(path: str) -> str:
    return path.removeprefix("TauCeti/").removesuffix(".lean")


def norm(message: str) -> str:
    return message.split(" / ")[0].strip()


def verdict(check: dict) -> tuple:
    return tuple(sorted((d["line"], norm(d["message"])) for d in check["diags"] if d["severity"] == "error"))


def table(header: list[str], rows: list[list[str]]) -> str:
    lines = ["| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
    lines += ["| " + " | ".join(row) + " |" for row in rows]
    return "\n".join(lines)


def main() -> int:
    records = [json.loads(line) for f in sorted(Path(sys.argv[1]).glob("*.jsonl")) for line in f.open()]
    checks = {(r["arm"], r["native"], r["file"], r["scenario"]): r for r in records if r["kind"] == "check"}
    memory = {(r["arm"], r["native"], r["scope"]): r for r in records if r["kind"] == "memory"}
    files = list(dict.fromkeys(r["file"] for r in records if r["kind"] == "check" and r["scenario"] in SCENARIOS))
    out = []

    for scenario, title in SCENARIOS.items():
        rows = []
        for arm, native in CONFIGS:
            row = [label(arm, native)]
            for f in files:
                c = checks.get((arm, native, f, scenario))
                if c is None:
                    row.append("not run")
                    continue
                cell = f"{c['seconds']:.2f}"
                p = c["parts"]
                if scenario == "cold" and arm == "beam":
                    cell += f" (serve {p['serve']:.2f} + sync {p['sync']:.2f})"
                if scenario == "cold" and arm == "fork":
                    cell += f" (parent {p['parent_ready']:.2f} + check {p['first_check']:.2f})"
                errors = len(verdict(c))
                if errors:
                    cell += f", {errors} error{'s' * (errors > 1)}"
                row.append(cell)
            rows.append(row)
        out += [f"### {title}", "", table(["arm", *map(short, files)], rows), ""]

    rows = []
    for arm, native in CONFIGS:
        for f in files:
            row = [label(arm, native), short(f)]
            for scenario in SCENARIOS:
                c, ref = checks.get((arm, native, f, scenario)), checks.get(("lake", False, f, scenario))
                if c is None:
                    row.append("not run")
                    continue
                v = verdict(c)
                text = "; ".join(f"L{line} {msg[:60]}" for line, msg in v) or "no errors"
                same = ref is not None and v == verdict(ref)
                row.append(f"{text} ({'agrees' if same else 'DIFFERS from lake'})")
            rows.append(row)
    out += ["### Verdicts against `lake build` (interpreted)", "", table(["arm", "file", *SCENARIOS], rows), ""]

    rows = []
    for arm, native in CONFIGS:
        for scope in [*files, "all-open"]:
            m = memory.get((arm, native, scope))
            if m is None:
                continue
            roles = defaultdict(list)
            for p in m["procs"]:
                roles[p["role"]].append(p)
            parts = []
            for role, ps in sorted(roles.items()):
                if role == "lean-beam":
                    continue
                peak = max(p["peak_rss_kib"] for p in ps) >> 10
                pss = max(p["max_pss_kib"] for p in ps) >> 10
                parts.append(f"{role} x{len(ps)}: RSS {peak}, PSS {pss}")
            dirty = ""
            if arm == "fork" and scope != "all-open":
                ends = [
                    checks[(arm, native, scope, s)]["parts"]["child_private_dirty_kib_end"] >> 10 for s in SCENARIOS
                ]
                peaks = [p["max_private_dirty_kib"] >> 10 for p in roles.get("fork-child", [])]
                dirty = f"{min(ends)}-{max(ends)} at end; sampled peak {max(peaks)}"
            rows.append(
                [
                    label(arm, native),
                    "3 files open" if scope == "all-open" else short(scope),
                    str(m["max_total_rss_mib"]),
                    str(m["max_total_pss_mib"]),
                    "; ".join(parts),
                    dirty,
                ]
            )
    out += [
        "### Memory (MiB). Totals are the largest sum over the arm's Lean processes in one 0.25 s sample; "
        "per-role RSS is the largest VmHWM, PSS the largest sample",
        "",
        table(
            [
                "arm",
                "scope",
                "max total RSS",
                "max total PSS",
                "per role (largest process)",
                "fork child Private_Dirty per check",
            ],
            rows,
        ),
        "",
    ]

    rows = []
    for arm, native in CONFIGS:
        roles = defaultdict(lambda: [0, 0, set()])
        for (a, n, _), m in memory.items():
            if (a, n) != (arm, native):
                continue
            for p in m["procs"]:
                entry = roles[p["role"]]
                entry[0 if p["native"] else 1] += 1
                if not p["native"] and native:
                    entry[2].add(" ".join(p["cmd"].split()[1:2]) or "(exited before argv was read)")
        rows.append(
            [
                label(arm, native),
                "; ".join(
                    f"{r}: {y} mapped, {no} not" + (f" (unmapped: {', '.join(sorted(why))})" if why else "")
                    for r, (y, no, why) in sorted(roles.items())
                ),
            ]
        )
    out += [
        "### libmathlib_native.so in /proc/<pid>/maps (processes seen by the sampler)",
        "",
        table(["arm", "per role"], rows),
        "",
    ]
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
