#!/usr/bin/env bash
# Build LeanMR's fork engine (ForkRepl) twice: static, as LeanMR's fastloop server links it, and against
# libleanshared, so LD_PRELOAD of the native Mathlib libraries can reach the interpreter.
# usage: build_fork_repl.sh [LEANMR_CHECKOUT]   (prints the output directory)
set -euo pipefail
src=${1:-/home/rudy/repos/misc/leanmr}
login=$(getent passwd "$(id -un)" | cut -d: -f6)
T=$login/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
R=$src/benchmarks/repl/.lake/build
key=$(cat "$src/research/firecracker-clones/moat/ForkRepl.lean" "$src/research/firecracker-clones/vsock_shim.c" | sha256sum | cut -c1-16)
out=$login/.cache/leanmr/race-forkrepl/$key
if [ -x "$out/fork_repl_static" ] && [ -x "$out/fork_repl_dyn" ]; then echo "$out"; exit 0; fi
mkdir -p "$out"
cd "$out"
cp "$src/research/firecracker-clones/moat/ForkRepl.lean" "$src/research/firecracker-clones/vsock_shim.c" .
mapfile -t objs < <(find "$R/ir/REPL" -name '*.c.o.export' ! -name 'Main.c.o.export' | sort)
gcc -O2 -c -fPIC "-I$T/include" vsock_shim.c -o vsock_shim.o
LEAN_PATH="$R/lib/lean:$T/lib/lean" "$T/bin/lean" -c ForkRepl.c ForkRepl.lean
"$T/bin/leanc" -O2 -rdynamic ForkRepl.c "${objs[@]}" vsock_shim.o -o fork_repl_static
"$T/bin/leanc" -c -O2 ForkRepl.c -o ForkRepl.o
# leanc's link line with libleanshared in place of the static Lean libraries (setup_native.sh: link_dyn).
"$T/bin/clang" --sysroot "$T" -fuse-ld=lld -rdynamic -o fork_repl_dyn ForkRepl.o "${objs[@]}" vsock_shim.o \
  -L "$T/lib" -L "$T/lib/glibc" -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared \
  -L "$T/lib/lean" -Wl,-rpath,"$T/lib/lean" \
  -lInit_shared -lleanshared_3 -lleanshared_2 -lleanshared_1 -lleanshared -lpthread -ldl -lrt -lm -pthread
echo "$out"
