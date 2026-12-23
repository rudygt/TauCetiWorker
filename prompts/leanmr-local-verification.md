### Local verification

The round keeps a warm Lean session. Give its commands short names first, once:

```bash
cat > __LEANMR_NAMES__ <<'EOF'
leanmr-check() { __LEANMR_CHECK__ "$@"; }
leanmr-goals() { __LEANMR_GOALS__ "$@"; }
leanmr-try() { __LEANMR_TRY__ "$@"; }
leanmr-lookup() { __LEANMR_LOOKUP__ "$@"; }
EOF
```

Every command you run starts a new shell, so load the names in each one that uses them:
`. __LEANMR_NAMES__; leanmr-check <File.lean>`. The examples below leave that part out.

Ask the session what a proof step has to prove before you write the step:

1. **Sketch.** Write the statement and the main steps, with `sorry` for each proof still missing, and run
   `leanmr-check <File.lean>` once. To repair a proof, go on with its first error instead (for
   `unsolved goals`, put `sorry` where the missing step belongs).
2. **Read the goal.** The check prints the hypotheses and goal at the first three `sorry`s of the file, below their
   warning. For another one, `leanmr-goals <File.lean> <theorem>` prints those at the first `sorry` of that theorem's
   proof, or at its first error when it has none.
3. **Try candidates on it** without editing the file: `leanmr-try <File.lean> <theorem> '<tactic>' '<tactic>'`
   (for example `leanmr-try TauCeti/Topology/CompactOpen.lean isOpen_foo 'simp [hx]' 'exact?'`) runs each in place
   of the tactic there, side by side from the same goals. It stops at the first that closes them; if none does, it
   prints the goals each one leaves or its error. When you expect a library lemma, include `exact?`, `apply?` or
   `rw?`: they search from the goal itself, take some seconds, and print the proof or the partial steps they found.
4. **Edit** the file with what worked, go to the next gap, and run `leanmr-check` when the proof is complete.

Do not guess at a step by editing the file and checking it again and again: goals and try show why it fails.

- `<theorem>` is the name of any declaration, with or without its namespaces. It stays right when edits move the
  lines, so do not look lines up. Goals and try print the place they used and the proof's other `sorry`s; for the
  second one, `leanmr-goals <File.lean> <theorem> 2` and `leanmr-try <File.lean> <theorem> '<tactic>' --sorry 2`.
- For any other step give its line, `leanmr-goals <File.lean> <LINE>`: the first tactic on that line. In
  `have h : P := by simp` that is the whole `have`; to work on the proof after `by`, give its column, counted
  from 0: `leanmr-goals <File.lean> <LINE> <COL>` and `leanmr-try <File.lean> <LINE> '<tactic>' --col <COL>`.
  Goals prints the `line:col` it used.
- Write tactics of several lines to a file as they would stand in the proof, with a line of just `---` between two
  of them, and pass `--tactics <file>` instead of quoting them.
- Goals and try read the file as it is on disk.

The first call on a file starts Lean with that file's imports, which takes from a few seconds to a minute; so does
the first one after its imports change or are rebuilt. Wait for it: the calls after it reuse that Lean. Goals and
try then answer in about a tenth of a second in the declaration you last checked, and most checks take under five
seconds.

`leanmr-check` takes each file you edited (for example `leanmr-check TauCeti/Topology/CompactOpen.lean`).
It re-checks the file against its already
built imports and prints `file:line:col: severity: message` lines. It elaborates again only from
your first edited declaration, and only the edited proof when you keep its statement, so an edit
inside one proof costs about as long as that proof. Warnings count as failures because TauCeti builds
with `warningAsError`. It applies the edits Lean spells out itself (unused simp arguments, deprecated names with their replacement, `Try this` character
diffs), keeps them only if the re-check adds no diagnostic, and prints a `fixed:` line for each: re-read
those lines before you edit near them. For an unknown identifier or constant it prints the closest
Mathlib and Tau Ceti theorem names (`did you mean ...`).
Do not run `lake build` while you work: a check compiles the edited files its file imports by itself,
and `lake build <Module>` only runs `leanmr-check` on that file here. When you change a statement, name
or instance other modules use, check that file, then the modules that import it
(`grep -rlE "import (all )?TauCeti.Topology.CompactOpen" TauCeti`). The real build is part of the
verification below.

Before you write a declaration, and again when you review your diff for Mathlib and Tau Ceti
duplicates, ask the lemma store whether the statement already exists:
`leanmr-lookup --file <File.lean> '<statement>'` (for example
`leanmr-lookup --file TauCeti/Topology/CompactOpen.lean '∀ x : ℝ, 0 ≤ Real.sqrt x'`). It
elaborates the statement against that file's imports and matches it, up to binder names, implicit
binders and `≥`/`≠` spellings, against every Lean, Mathlib and Tau Ceti theorem, usually in under
a second once Lean runs with those imports. Write every variable as a binder: the file's `variable`s
and `open`s do not apply (pass `--open NAMESPACE`). `--name SUBSTRING` searches declaration names. A match means reuse it;
no match is not proof of novelty, so still search by name and defining formula.

After your last source edit, run the shared local verification once, synchronously. It is
required before any push, however small the edit, and checks never replace it. The push helper refuses files it
has not passed on, so run it on what you are going to commit, and again after any later edit:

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
After a failure, repair it with targeted checks and rerun the failing phase (`sources`, `axioms`,
`module-system`, `style`, `environment` or `shim-expiry`) as needed, then run the full
verification once more before pushing. Repeat successful checks only if their inputs changed. Push work when it is ready: anything unpushed is
discarded when the round ends.

If verification reports resource exhaustion or exits 75, stop retrying in this round; the worker
retries with backoff. Do not edit mathematics to
fix host resource failures, and never describe deferred verification as green.

In your report quote the `scope:` and `local-axioms:` results and describe the verification as
local checks, not CI. A full CI scope policy never means a full local axiom audit ran.
