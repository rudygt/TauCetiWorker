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

For a merge base not seen before, the ownership comes from git: `git ls-tree` names the blob of
every source, and what a blob owns is kept beside the other two, also for blobs of other bases. So
only sources that are new to this machine are read. The lint's own `--context-cache` lives in the
checkout's `.lake`, which a cleanup removes, forgets the sources of other bases, and has to read
and hash every file; it is still used for the blobs it knows.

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
import contextlib
import hashlib
import inspect
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unicodedata
from concurrent.futures import ProcessPoolExecutor

CACHE_ENTRIES = 8
BLOBS = 400_000  # sources remembered, about four times the library's
BATCH = 4_000  # sources in memory at a time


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
    store(directory, name, value)
    return value


def store(directory: pathlib.Path, name: str, value) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=directory, suffix=".tmp", delete=False) as stream:
        json.dump(value, stream)
    os.replace(stream.name, directory / f"{name}.json")
    kind = name.split("-", 1)[0]
    for stale in sorted(directory.glob(f"{kind}-*.json"), key=lambda p: p.stat().st_mtime)[:-CACHE_ENTRIES]:
        stale.unlink(missing_ok=True)


def owned_by(texts: list[str]) -> list[list[list[str]]]:
    """What each source owns, in the order given."""
    import lean_source

    return [sorted(map(list, lean_source.own_declaration_paths({pathlib.Path("source"): text}))) for text in texts]


def read_blobs(root: pathlib.Path, blobs: list[str]) -> list[str]:
    """The sources as `Path.read_text(errors="ignore")` gives them."""
    done = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=root,
        input="\n".join(blobs).encode() + b"\n",
        capture_output=True,
        check=True,
    )
    out, texts, at = done.stdout, [], 0
    for blob in blobs:
        end = out.index(b"\n", at)
        name, kind, size = out[at:end].split()
        if name.decode() != blob or kind != b"blob":
            raise ValueError(f"git cat-file answered {out[at:end]!r} for {blob}")
        at = end + 1 + int(size)
        texts.append(out[end + 1 : at].decode(errors="ignore").replace("\r\n", "\n").replace("\r", "\n"))
        at += 1
    return texts


def tree_ownership(root: pathlib.Path, tree: str, directory: pathlib.Path, name: str, context) -> list[list[str]]:
    """What the sources of the git tree own. Raises when git cannot tell."""
    listing = subprocess.run(["git", "ls-tree", "-r", "-z", tree], cwd=root, capture_output=True, check=True).stdout
    rows = [row.split(b"\t", 1) for row in listing.split(b"\0") if row.endswith(b".lean")]
    blobs = sorted({head.split()[2].decode() for head, _ in rows})
    known = stored(directory, name) or {}
    missing = [blob for blob in blobs if blob not in known]
    parsed = 0
    with ProcessPoolExecutor() if len(missing) > 200 else contextlib.nullcontext() as pool:
        for start in range(0, len(missing), BATCH):
            left = {}
            batch = missing[start : start + BATCH]
            for blob, text in zip(batch, read_blobs(root, batch), strict=True):
                paths = context and context.entries["ownership"].get(hashlib.sha256(text.encode()).hexdigest())
                if isinstance(paths, list):
                    known[blob] = paths
                else:
                    left[blob] = text
            parsed += len(left)
            texts = list(left.values())
            chunks = [texts[i : i + 50] for i in range(0, len(texts), 50)]
            results = (pool.map if pool else map)(owned_by, chunks)
            known.update(zip(left, (paths for chunk in results for paths in chunk), strict=True))
    if missing:
        if len(known) > BLOBS:
            known = {blob: known[blob] for blob in blobs}
        store(directory, name, known)
    print(f"lint-dot-notation: {len(missing)} of {len(blobs)} sources at the merge base were new here, {parsed} parsed")
    return sorted(map(list, {tuple(path) for blob in blobs for path in known[blob]}))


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
    base_owned = stored(directory, base_key)
    if base_owned is None:
        try:
            base_owned = tree_ownership(library.parent, library_key, directory, f"blobs-{digest}", context)
            store(directory, base_key, base_owned)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            print(f"lint-dot-notation: reading every source, git did not list them: {error}", file=sys.stderr)
    if base_owned is None and (added or removed):
        # The current tree's ownership differs from the merge base's (it adds paths, or drops inert
        # ones): it must not be kept under the merge base's key, where a later change from that base
        # would read it as the base's.
        owned = {tuple(path) for path in whole_library()}
    else:
        if base_owned is None:
            base_owned = cached(directory, base_key, whole_library)
        owned = {tuple(path) for path in base_owned} | added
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
