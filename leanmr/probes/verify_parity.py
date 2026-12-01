"""Compare leanmr-verify with the official phase on synthetic violations, restoring the checkout after each.

Run inside the view, one case at a time (each case runs Lean):
  python -m leanmr.inview -- python leanmr/probes/verify_parity.py OUTDIR CASE...
Each case writes OUTDIR/CASE/{fast,official}.log and prints exit codes and any official violation
line missing from the fast output.
"""

import re
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

WORKTREE = Path(__file__).resolve().parents[2]
DIRECT_LIMIT = "TauCeti/RingTheory/Idempotents/DirectLimit.lean"
DESCENT = "TauCeti/RingTheory/Etale/FiniteEtaleSplit/Descent.lean"
QUOTIENT = "TauCeti/RingTheory/TensorProduct/Quotient.lean"
HEADER_TAIL = "import Mathlib.Data.Fintype.Order\n"
LONG_FILE = "TauCeti/LeanmrParity/Long.lean"
UNBUILT = "TauCeti/LeanmrParity/Unbuilt.lean"
# Stands for a file listing the checkout's changed modules plus UNBUILT, as the scoped phase receives them.
MODULES = "{modules}"
CHANGED_MODULES = (
    "TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic",
    "TauCeti.RingTheory.Etale.FiniteEtaleSplit.Descent",
    "TauCeti.RingTheory.Idempotents.DirectLimit",
    "TauCeti.RingTheory.TensorProduct.Quotient",
)
OWNED_PROBE = ("\nnamespace TauCeti\n\n/-- A probe type owned by Tau Ceti. -/\nstructure LeanmrParityOwned : Type where\n"
               "  /-- The probe's value. -/\n  value : Nat\n\nend TauCeti\n")
DOT_PROBE = "\nnamespace TauCeti\n\ntheorem Nat.leanmrParityProbe (n : Nat) : n = n := rfl\n\nend TauCeti\n"
COPYRIGHT = """/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
"""


@dataclass(frozen=True)
class Case:
    edits: dict  # path -> (old, new) replacement, or None to append `new`, or a str for a new file
    official: tuple
    fast: tuple = (sys.executable, str(WORKTREE / "scripts/leanmr-verify"), "verify", "--policy", "ordinary")


def phase(name):
    return (sys.executable, str(WORKTREE / "scripts/tauceti-local-checks"), name, "--policy", "ordinary")


CASES = {
    "a-forbidden-import": Case({DIRECT_LIMIT: (HEADER_TAIL, HEADER_TAIL + "public import TauCetiReview.Leanmr.Parity\n")},
                               phase("sources")),
    "b-missing-import": Case({DIRECT_LIMIT: (HEADER_TAIL, HEADER_TAIL + "public import TauCeti.LeanmrParity.Missing\n")},
                             phase("sources")),
    "c-broken-proof": Case({DIRECT_LIMIT: (None, "\ntheorem leanmr_parity_broken : (1 : Nat) = 2 := rfl\n")},
                           ("lake", "build", "--iofail")),
    "d-importer-breaks": Case({QUOTIENT: ("(p : MvPolynomial σ R) :\n    (quotientTensorQuotientEquivSum I J).symm "
                                          "(Ideal.Quotient.mk _ (rename Sum.inl p))",
                                          "(p : MvPolynomial σ R) (_h : I = I) :\n    (quotientTensorQuotientEquivSum I J).symm "
                                          "(Ideal.Quotient.mk _ (rename Sum.inl p))")},
                              ("lake", "build", "--iofail")),
    "e-no-module-keyword": Case({DESCENT: ("-/\nmodule\n", "-/\n")}, phase("sources")),
    "f-long-new-file": Case({LONG_FILE: COPYRIGHT + "module\n\n" + "".join(f"-- filler {i}\n" for i in range(1300))},
                            phase("sources")),
    "g-dot-notation": Case({DIRECT_LIMIT: (None, DOT_PROBE)}, phase("dot-notation")),
    "g2-ownership-change": Case({DIRECT_LIMIT: (None, OWNED_PROBE)}, phase("dot-notation")),
    "g-full-verify": Case({DIRECT_LIMIT: (None, DOT_PROBE)}, phase("verify")),
    "e2-module-system-phase": Case({UNBUILT: "module\n"}, phase("module-system"),
                                   ("lake", "env", "lean", "--run", str(WORKTREE / "leanmr/ModuleSystemScoped.lean"),
                                    MODULES)),
    "h-source-option": Case({DIRECT_LIMIT: (None, "\nset_option linter.all false\n")}, phase("sources")),
}
# Lake's per-job success lines and the dot-notation parse-cache tally depend on what earlier runs left
# in the build and parse caches, not on the verdict.
NOISE = re.compile(r"^(scope: |✔ |Build completed|\[inview\]|lint-dot-notation: parsed context for )")


def normalize(line):
    line = re.sub(r"\[\d+/\d+\]", "[k/N]", line)
    line = re.sub(r"\(\d+ jobs\)", "(N jobs)", line)
    line = re.sub(r" \([\d.]+m?s\)$", "", line)
    return re.sub(r"/tmp/[\w./-]+", "<tmp>", line).rstrip()


def run(command, log):
    """Run `command`, writing its merged output to `log` with each line's arrival time since the start."""
    began = time.monotonic()
    lines = []
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace") as proc:
        for line in proc.stdout:
            lines.append((time.monotonic() - began, line))
    log.write_text("".join(f"{at:8.1f} {line}" for at, line in lines))
    return proc.returncode, time.monotonic() - began, "".join(line for _, line in lines)


def clean():
    status = subprocess.run(["git", "status", "--short", "--untracked-files=all"], capture_output=True, text=True).stdout
    ignored = subprocess.run(["git", "ls-files", "--others", "--ignored", "--exclude-standard", "--", "TauCeti"],
                             capture_output=True, text=True).stdout
    head = subprocess.run(["git", "rev-parse", "--short=10", "HEAD"], capture_output=True, text=True).stdout.strip()
    return status + ignored, head


def apply(case):
    saved = {}
    for path, edit in case.edits.items():
        target = Path(path)
        if isinstance(edit, str):
            saved[path] = None
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(edit)
            continue
        old, new = edit
        text = target.read_text()
        saved[path] = text
        if old is None:
            target.write_text(text + new)
        else:
            assert text.count(old) == 1, f"{path}: edit anchor must occur once"
            target.write_text(text.replace(old, new))
    return saved


def restore(saved):
    for path, text in saved.items():
        target = Path(path)
        if text is None:
            target.unlink()
            for parent in target.parents:
                if parent == Path("TauCeti") or any(parent.iterdir()):
                    break
                parent.rmdir()
        else:
            target.write_text(text)
    subprocess.run(["git", "update-index", "-q", "--refresh"])


def main():
    out = Path(sys.argv[1])
    for name in sys.argv[2:]:
        case = CASES[name]
        dirty, head = clean()
        assert not dirty and head == "606f730f37", f"checkout not clean before {name}: {head}\n{dirty}"
        directory = out / name
        directory.mkdir(parents=True, exist_ok=True)
        modules = directory / "modules.txt"
        modules.write_text("".join(m + "\n" for m in (*CHANGED_MODULES, UNBUILT[:-5].replace("/", "."))))
        saved = apply(case)
        try:
            fast = run([str(modules) if arg == MODULES else arg for arg in case.fast], directory / "fast.log")
            official = run(list(case.official), directory / "official.log")
        finally:
            restore(saved)
        dirty, head = clean()
        fast_lines = {normalize(line) for line in fast[2].splitlines()}
        missing = [line for line in map(normalize, official[2].splitlines())
                   if line and not NOISE.match(line) and line not in fast_lines]
        print(f"{name}: fast exit {fast[0]} in {fast[1]:.1f}s; official exit {official[0]} in {official[1]:.1f}s; "
              f"official lines missing from fast: {len(missing)}; "
              f"restored: {not dirty and head == '606f730f37'}", flush=True)
        for line in missing:
            print(f"    missing: {line}")
        assert not dirty, f"checkout not restored after {name}:\n{dirty}"


if __name__ == "__main__":
    main()
