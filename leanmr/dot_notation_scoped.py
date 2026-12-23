"""`lint-dot-notation.py --only-modules`, reading only the changed sources.

The official lint reads and hashes every TauCeti and Mathlib source on each run (about 64k files,
10 s alone and 34 s next to a build) for two whole-tree inputs: the namespace names Mathlib's
sources use, and the namespaces TauCeti's sources own. Its findings come from the `--only-modules`
files alone. fast_verify runs this only for a scoped change that leaves TauCeti's ownership as it
was at the merge base or only adds to it, so both inputs are functions of keys it passes in: the
merge-base Lake manifest (which pins Mathlib) and the merge-base library tree, plus ADDED, the
JSON list of namespace paths the changed files own now and did not before. Unchanged files own
what they owned at the merge base, so the merge-base ownership plus ADDED is the current one.
The two are cached under the keys and the parser's own bytes, and the official `main` then runs
with its library listing narrowed to the changed files.

Added ownership alone would make the official script check every file. It cannot add a finding
there: a declaration is one only when its namespace path is not owned. So the changed files are
checked exactly as the official `--only-modules` run checks them when ownership is unchanged.

REMOVED lists paths the changed files dropped. fast_verify sends them here only when each one's
final component is not a Mathlib namespace name, so none can turn a reference anywhere into a
finding (see `find_violations`); they are left in `owned` (harmless) and only mark ownership as
not equal to the base, so the base ownership is not cached under the merge-base key.

usage: dot_notation_scoped.py SCRIPTS CACHE MANIFEST_KEY LIBRARY_KEY [ADDED [REMOVED]] -- LINT_ARGS...
"""

import argparse
import hashlib
import inspect
import json
import os
import pathlib
import sys
import tempfile
import unicodedata

CACHE_ENTRIES = 8


def stored(directory: pathlib.Path, name: str):
    try:
        return json.loads((directory / f"{name}.json").read_text())
    except (OSError, ValueError):
        return None


def cached(directory: pathlib.Path, name: str, compute):
    value = stored(directory, name)
    if value is not None:
        return value
    value = compute()
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=directory, suffix=".tmp", delete=False) as stream:
        json.dump(value, stream)
    os.replace(stream.name, directory / f"{name}.json")
    kind = name.split("-", 1)[0]
    for stale in sorted(directory.glob(f"{kind}-*.json"), key=lambda p: p.stat().st_mtime)[:-CACHE_ENTRIES]:
        stale.unlink(missing_ok=True)
    return value


def main(argv: list[str]) -> int:
    split = argv.index("--")
    scripts, cache, manifest_key, library_key, *rest = argv[:split]
    added = {tuple(path) for path in json.loads(rest[0])} if rest else set()
    removed = {tuple(path) for path in json.loads(rest[1])} if len(rest) > 1 else set()
    lint_args = argv[split + 1 :]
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
        collect = lean_source.own_declaration_paths_parallel
        by_path = "sources" in inspect.signature(collect).parameters  # TauCetiTools before December 23, 2026
        owned = collect(sources if by_path else sources.values(), context)
        if context is not None:
            # `save` keeps only the entries this run used; the Mathlib ones came from our cache.
            context.used["namespaces"].update(context.entries["namespaces"])
            context.save()
        return sorted(map(list, owned))

    names = cached(
        directory,
        f"namespaces-{digest}-{manifest_key}",
        lambda: sorted(lean_source.mathlib_namespaces(known.mathlib_root, context)),
    )
    base_key = f"ownership-{digest}-{library_key}"
    if (added or removed) and stored(directory, base_key) is None:
        # The current tree's ownership differs from the merge base's (it adds paths, or drops inert
        # ones): it must not be kept under the merge base's key, where a later change from that base
        # would read it as the base's.
        owned = {tuple(path) for path in whole_library()}
    else:
        owned = {tuple(path) for path in cached(directory, base_key, whole_library)} | added
    if added:
        print(
            "lint-dot-notation: this change adds the Tau Ceti namespaces "
            + ", ".join(sorted(".".join(path) for path in added))
            + "; added ownership only removes findings elsewhere, so the changed files are checked with it"
        )

    root = library.parent
    changed = [
        root / (name.strip().replace(".", "/") + ".lean")
        for name in known.only_modules.read_text().splitlines()
        if name.strip()
    ]

    def rglob(self, pattern, *args, **kwargs):
        if self == library and pattern == "*.lean":
            return iter([path for path in changed if path.is_file()])
        return real_rglob(self, pattern, *args, **kwargs)

    lean_source.mathlib_namespaces = lambda _root, _context=None: set(names)
    lean_source.own_declaration_paths_parallel = lambda _sources, _context=None: set(owned)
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
