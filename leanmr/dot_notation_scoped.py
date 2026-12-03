"""`lint-dot-notation.py --only-modules`, reading only the changed sources.

The official lint reads and hashes every TauCeti and Mathlib source on each run (about 64k files,
10 s alone and 34 s next to a build) for two whole-tree inputs: the namespace names Mathlib's
sources use, and the namespaces TauCeti's sources own. Its findings come from the `--only-modules`
files alone. fast_verify runs this only for a scoped change that leaves TauCeti's ownership as it
was at the merge base, so both inputs are functions of keys it passes in: the merge-base Lake
manifest (which pins Mathlib) and the merge-base library tree. They are cached under those keys
and the parser's own bytes, and the official `main` then runs with its library listing narrowed
to the changed files.

usage: dot_notation_scoped.py SCRIPTS CACHE MANIFEST_KEY LIBRARY_KEY -- LINT_ARGS...
"""

import argparse
import hashlib
import json
import os
import pathlib
import sys
import tempfile
import unicodedata

CACHE_ENTRIES = 8


def cached(directory: pathlib.Path, name: str, compute):
    path = directory / f"{name}.json"
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError):
        pass
    value = compute()
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=directory, suffix=".tmp", delete=False) as stream:
        json.dump(value, stream)
    os.replace(stream.name, path)
    kind = name.split("-", 1)[0]
    for stale in sorted(directory.glob(f"{kind}-*.json"), key=lambda p: p.stat().st_mtime)[:-CACHE_ENTRIES]:
        stale.unlink(missing_ok=True)
    return value


def main(argv: list[str]) -> int:
    split = argv.index("--")
    scripts, cache, manifest_key, library_key = argv[:split]
    lint_args = argv[split + 1:]
    sys.path.insert(0, scripts)
    import lean_source

    parser = argparse.ArgumentParser(add_help=False)
    for option in ("--mathlib-root", "--source-root", "--context-cache", "--only-modules", "--base-source-root"):
        parser.add_argument(option, type=pathlib.Path)
    known, _ = parser.parse_known_args(lint_args)
    library = known.source_root
    if known.only_modules is None or known.base_source_root != library:
        return lean_source.main(lint_args)  # not the unchanged-ownership call this file is for

    version = repr((sys.version_info[:2], unicodedata.unidata_version)).encode()
    digest = hashlib.sha256(pathlib.Path(lean_source.__file__).read_bytes() + version).hexdigest()[:16]
    directory = pathlib.Path(cache)
    context = lean_source.ParsingContext(known.context_cache) if known.context_cache else None
    real_rglob = pathlib.Path.rglob

    def whole_library():
        sources = {path: path.read_text(errors="ignore") for path in real_rglob(library, "*.lean")}
        owned = lean_source.own_declaration_paths_parallel(sources, context)
        if context is not None:
            # `save` keeps only the entries this run used; the Mathlib ones came from our cache.
            context.used["namespaces"].update(context.entries["namespaces"])
            context.save()
        return sorted(map(list, owned))

    names = cached(
        directory, f"namespaces-{digest}-{manifest_key}",
        lambda: sorted(lean_source.mathlib_namespaces(known.mathlib_root, context)),
    )
    owned = cached(directory, f"ownership-{digest}-{library_key}", whole_library)

    root = library.parent
    changed = [
        root / (name.strip().replace(".", "/") + ".lean")
        for name in known.only_modules.read_text().splitlines() if name.strip()
    ]

    def rglob(self, pattern, *args, **kwargs):
        if self == library and pattern == "*.lean":
            return iter([path for path in changed if path.is_file()])
        return real_rglob(self, pattern, *args, **kwargs)

    lean_source.mathlib_namespaces = lambda _root, _context=None: set(names)
    lean_source.own_declaration_paths_parallel = lambda _sources, _context=None: {tuple(p) for p in owned}
    pathlib.Path.rglob = rglob
    # Without --context-cache: `main` would save only the entries this narrowed run used.
    forwarded, skip = [], False
    for arg in lint_args:
        if skip:
            skip = False
        elif arg == "--context-cache":
            skip = True
        elif not arg.startswith("--context-cache="):
            forwarded.append(arg)
    return lean_source.main(forwarded)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
