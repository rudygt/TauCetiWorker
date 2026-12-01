"""Build native shared libraries for the worker's shared Mathlib closure.

Mathlib's cache already carries the C code of every module (`build/<pkg>/ir/**/*.c`). This compiles
it the way Lake builds `<lib>:shared` (`leanc -O3 -DNDEBUG -DLEAN_EXPORTING`, one shared library per
package, linked against its dependencies) into a directory of its own, so the shared build entry
stays untouched. Loading the libraries into `lean` (LD_PRELOAD or --load-dynlib) makes the
interpreter call compiled tactic code; LeanMR measured 2.35x faster checking with byte-identical
output.

Usage: python -m leanmr.native_mathlib [--key KEY] [--jobs N]
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import time
from pathlib import Path

POOL = Path.home() / ".cache/tauceti/mathlib-builds/v4"
OUT = Path.home() / ".cache/leanmr/native"
TOOLCHAIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0-rc1"
# Dependencies first: each library links against the ones before it.
ORDER = ("batteries", "Qq", "aesop", "plausible", "proofwidgets", "Cli", "importGraph", "LeanSearchClient", "mathlib")
# The library each package's `:shared` target links. A package's cache can also carry C for other
# targets (Mathlib's `Cache` tool), which would collide with the library's own symbols.
LIBRARY_ROOT = {
    "batteries": "Batteries", "Qq": "Qq", "aesop": "Aesop", "plausible": "Plausible",
    "proofwidgets": "ProofWidgets", "Cli": "Cli", "importGraph": "ImportGraph",
    "LeanSearchClient": "LeanSearchClient", "mathlib": "Mathlib",
}
LEANC_ARGS = ("-O3", "-DNDEBUG", "-DLEAN_EXPORTING")


def current_key() -> str:
    view = Path.home() / ".local/share/tauceti/checkouts/worker1/TauCeti/.lake/tauceti-mathlib/view.json"
    return json.loads(view.read_text())["key"]


def compile_one(leanc: Path, c: Path, o: Path) -> tuple[Path, str]:
    if o.exists() and o.stat().st_mtime >= c.stat().st_mtime:
        return o, ""
    o.parent.mkdir(parents=True, exist_ok=True)
    tmp = o.with_suffix(f".tmp{os.getpid()}")
    proc = subprocess.run(
        ["nice", "-n", "19", str(leanc), "-c", *LEANC_ARGS, "-o", str(tmp), str(c)], capture_output=True, text=True
    )
    if proc.returncode:
        return o, proc.stderr[-2000:]
    tmp.replace(o)
    return o, ""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--key", default=None)
    ap.add_argument("--jobs", type=int, default=6)
    args = ap.parse_args()
    key = args.key or current_key()
    entry = POOL / "entries" / key / "build"
    out = OUT / key
    leanc = TOOLCHAIN / "bin" / "leanc"
    libdir = out / "lib"
    libdir.mkdir(parents=True, exist_ok=True)
    built: list[Path] = []
    report = {"key": key, "packages": {}}
    for pkg in ORDER:
        ir = entry / pkg / "ir"
        root = LIBRARY_ROOT[pkg]
        sources = sorted([*(ir / root).rglob("*.c"), *([ir / f"{root}.c"] if (ir / f"{root}.c").is_file() else [])])
        if not sources:
            continue
        started = time.monotonic()
        objects = [out / "obj" / pkg / c.relative_to(ir).with_suffix(".o") for c in sources]
        failures = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for o, err in pool.map(lambda pair: compile_one(leanc, *pair), zip(sources, objects)):
                if err:
                    failures.append((o, err))
        if failures:
            for o, err in failures[:3]:
                print(f"compile failed: {o}\n{err}", file=sys.stderr)
            return 1
        compiled = time.monotonic() - started
        lib = libdir / f"lib{pkg}_native.so"
        rsp = out / f"{pkg}.rsp"
        rsp.write_text("\n".join(str(o) for o in objects) + "\n")
        link = [
            str(leanc), "-shared", "-o", str(lib), f"@{rsp}",
            f"-L{libdir}", *[f"-l{p.name[3:-3]}" for p in built],
            f"-L{TOOLCHAIN / 'lib/lean'}", "-lLake_shared",
            f"-Wl,-rpath,$ORIGIN:{TOOLCHAIN / 'lib/lean'}",
        ]
        proc = subprocess.run(link, capture_output=True, text=True)
        if proc.returncode:
            print(f"link failed for {pkg}:\n{proc.stderr[-3000:]}", file=sys.stderr)
            return 1
        built.append(lib)
        report["packages"][pkg] = {
            "modules": len(sources),
            "compile_s": round(compiled, 1),
            "link_s": round(time.monotonic() - started - compiled, 1),
            "lib_mib": round(lib.stat().st_size / 2**20, 1),
        }
        print(f"{pkg}: {len(sources)} modules, {report['packages'][pkg]}", flush=True)
    preload = [str(TOOLCHAIN / "lib/lean/libLake_shared.so"), *map(str, built)]
    (out / "preload.txt").write_text(":".join(preload) + "\n")
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"LD_PRELOAD list: {out / 'preload.txt'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
