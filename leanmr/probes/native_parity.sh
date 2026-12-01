#!/usr/bin/env bash
# Compile modules interpreted and with native Mathlib, compare every output with the cached build.
# Run inside the view: python -m leanmr.inview -- bash leanmr/probes/native_parity.sh OUT_DIR MODULE_FILE...
set -euo pipefail
out=$1; shift
mkdir -p "$out"
login=$(getent passwd "$(id -un)" | cut -d: -f6)
key=$(python3 -c 'import json; print(json.load(open(".lake/tauceti-mathlib/view.json"))["key"])')
preload=$(cat "$login/.cache/leanmr/native/$key/preload.txt")
lean="$login/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean"

for file in "$@"; do
  module=$(echo "${file%.lean}" | tr / .)
  rel=${file%.lean}
  lake setup-file "$file" > "$out/$module.setup.json"
  for mode in interpreted native; do
    dir="$out/$mode/$module"
    mkdir -p "$dir"
    if [ "$mode" = native ]; then export LD_PRELOAD=$preload; else unset LD_PRELOAD; fi
    start=$(date +%s.%N)
    "$lean" --setup "$out/$module.setup.json" -o "$dir/out.olean" -i "$dir/out.ilean" "$file" > "$dir/log.txt" 2>&1 &
    pid=$!
    mapped=no
    while kill -0 "$pid" 2>/dev/null; do
      if grep -q libmathlib_native.so "/proc/$pid/maps" 2>/dev/null; then mapped=yes; fi
      peak=$(awk '/VmHWM/ {print $2}' "/proc/$pid/status" 2>/dev/null || true)
      [ -n "${peak:-}" ] && echo "$peak" > "$dir/peak_kib"
      sleep 0.2
    done
    wait "$pid" && rc=0 || rc=$?
    unset LD_PRELOAD
    end=$(date +%s.%N)
    same=()
    for ext in olean olean.server olean.private; do
      if cmp -s "$dir/out.$ext" ".lake/build/lib/lean/$rel.$ext"; then same+=("$ext=identical"); else same+=("$ext=DIFFERS"); fi
    done
    printf '%s %-11s rc=%s wall=%.1fs peak=%sMiB libmathlib_native_mapped=%s %s\n' \
      "$module" "$mode" "$rc" "$(echo "$end - $start" | bc)" "$(( $(cat "$dir/peak_kib" 2>/dev/null || echo 0) / 1024 ))" \
      "$mapped" "${same[*]}"
  done
done
