### Local verification

Iterate with the round's warm Lean session: after each edit, run
`__LEANMR_CHECK__ <File.lean>` for each file you edited (for example
`__LEANMR_CHECK__ TauCeti/Topology/CompactOpen.lean`). It re-checks the file against its already
built imports, usually in about a second, and prints `file:line:col: severity: message` lines.
Warnings count as failures because TauCeti builds with `warningAsError`. Without a live session it
falls back to `lake build` on the same modules. When you change a statement, name or instance other
modules use, run `lake build` on that module first, then check the modules that import it
(`grep -rl "import TauCeti.Topology.CompactOpen" TauCeti`).

Before you write a declaration, and again when you review your diff for Mathlib and Tau Ceti
duplicates, ask the lemma store whether the statement already exists:
`__LEANMR_LOOKUP__ --file <File.lean> '<statement>'` (for example
`__LEANMR_LOOKUP__ --file TauCeti/Topology/CompactOpen.lean '∀ x : ℝ, 0 ≤ Real.sqrt x'`). It
elaborates the statement against that file's imports and matches it, up to binder names, implicit
binders and `≥`/`≠` spellings, against every Mathlib and Tau Ceti theorem, usually in under a
second once warm. Write every variable as a binder: the file's `variable`s and `open`s do not apply
(pass `--open NAMESPACE`). `--name SUBSTRING` searches declaration names. A match means reuse it;
no match is not proof of novelty, so still search by name and defining formula.

After your last source edit, run the shared local verification once, synchronously. It is
required before any push, however small the edit, and targeted builds never replace it:

```bash
__LEANMR_VERIFY__ verify --policy __SCOPE_POLICY__
```

It runs the same checks as `__LOCAL_CHECKS__ verify` (the entry point for `lake test` and
`lake lint`), limited to your changed files and the modules that import them; anything it cannot
limit safely falls back to the full shared verification. It runs
cheap source guards, `lake build --iofail` of the changed modules and their importers, shim checks, changed-module
axiom diagnostics, the module-system audit, source style and changed-module environment lint.
It calculates scope from local Git state, including your uncommitted and newly created files;
do not fetch or query GitHub to calculate scope. Unknown scope is incomplete verification.

Preparation already provided Mathlib and its dependencies; do not run `lake exe cache get` or
`lake update`. If the Mathlib pin changes under you, stop and report instead of fetching or building Mathlib.
Do not run the old scope recipe, `scripts/lint-scope.sh`, `scripts/lint-env.sh` or `lake exe axioms`
alongside the shared checks. Local axiom diagnostics check direct references in changed modules;
full transitive axiom and global declaration-ownership audits remain in CI.

Keep commands in the foreground and wait for their actual exit. Each command may run up to the
worker's command limit (an hour unless the worker says otherwise, never past the round): omit a
shorter tool timeout. Compiler capacity waits count toward wall time; do not impose a ten-minute
timeout or start a second verification while the first is running. If a build or verification is
stopped at the limit, run it again: Lake keeps what it built and phase receipts keep what passed. If Codex returns a session ID,
wait on that session with write_stdin until it exits. If piping output, use `set -o pipefail`.
After a failure, repair it with targeted builds and rerun the failing phase (`sources`, `axioms`,
`module-system`, `style`, `environment` or `shim-expiry`) as needed, then run the full
verification once more before pushing. Repeat successful checks only if their inputs changed. Push work when it is ready: anything unpushed is
discarded when the round ends.

If verification reports resource exhaustion or exits 75, stop retrying in this round; the worker
retries with backoff. Do not edit mathematics to
fix host resource failures, and never describe deferred verification as green.

In your report quote the `scope:` and `local-axioms:` results and describe the verification as
local checks, not CI. A full CI scope policy never means a full local axiom audit ran.
