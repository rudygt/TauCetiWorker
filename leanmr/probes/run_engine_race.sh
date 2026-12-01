#!/usr/bin/env bash
# Run every engine_race.py configuration once, one at a time, then render the tables.
# Run inside the view: python -m leanmr.inview -- bash leanmr/probes/run_engine_race.sh OUT_DIR FORK_DIR FILE...
# FORK_DIR is the directory build_fork_repl.sh prints.
set -uo pipefail
out=$1 fork=$2; shift 2
here=$(dirname "$(readlink -f "$0")")
race=(python3 "$here/engine_race.py")
mkdir -p "$out"
uptime | tee "$out/uptime-start.txt"
"${race[@]}" --arm lake --warm-cache --out "$out/warm.jsonl" "$@"
for arm in lake beam fork; do
  for native in "" --native; do
    name=$arm${native:+-native}
    echo "== $name"
    "${race[@]}" --arm $arm $native --fork-dir "$fork" --out "$out/$name.jsonl" "$@" || echo "FAILED: $name"
  done
done
for arm in beam fork; do
  for native in "" --native; do
    name=$arm${native:+-native}-all-open
    echo "== $name"
    "${race[@]}" --arm $arm $native --all-open --fork-dir "$fork" --out "$out/$name.jsonl" "$@" || echo "FAILED: $name"
  done
done
modules=()
for f in "$@"; do modules+=("$(echo "${f%.lean}" | tr / .)"); done
echo "== final lake build of the originals"
lake build "${modules[@]}" 2>&1 | tail -3
echo "== git status"
git status --short
uptime | tee "$out/uptime-end.txt"
python3 "$here/engine_race_report.py" "$out" > "$out/report.md"
