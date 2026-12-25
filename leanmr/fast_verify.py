#!/usr/bin/env python3
"""A scoped, incremental `local_checks.py verify --policy ordinary`.

TauCeti's main is always green and CI reruns every check in full, so for an ordinary scoped
change the official verdict equals the full checks restricted to what the diff can affect.
Each phase gives the official phase's verdict and output on that narrowed input: a module
whose inputs are byte-identical to the merge base keeps the base's verdict. Any other phase,
scope or policy runs the official check unchanged.

Usage: fast_verify.py verify [--base REF] [--policy ordinary]  (the official arguments)
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import unicodedata
from collections import deque
from collections.abc import Callable
from dataclasses import dataclass
from functools import cached_property
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from typing import NamedTuple

from tauceti_tools.project import checkout_root
from tauceti_tools.templates import import_shared

HERE = Path(__file__).resolve().parent
OFFICIAL = (
    "import sys; from tauceti_tools.templates import run_script; "
    "raise SystemExit(run_script('local_checks.py', sys.argv[1:]))"
)
# local_checks.sources keeps this regex inline, so it cannot be imported.
BOUNDARY = re.compile(r"(?m)^\s*(?:public\s+)?import\s+(?:TauCetiRoadmap|TauCetiReview)\b")
# Past this many affected modules the explicit target list nears ARG_MAX; build the default target.
MAX_TARGETS = 10_000
HEADER_PREFIX = 16_384
GRAPH_CACHE_ENTRIES = 4
# How long a build may run here before the round's remote server gets it.
REMOTE_AFTER_SECONDS = 0.0
REMOTE_BUILD_SECONDS = 7200.0
REMOTE_LINT_SECONDS = 1800.0  # with the wait for the server's other builds
REMOTE_CHECK_SECONDS = 300.0  # of one lint there


def run_official(argv: list[str]) -> None:
    os.execv(sys.executable, [sys.executable, "-c", OFFICIAL, *argv])


def load_script(directory: Path, name: str):
    spec = spec_from_file_location(name.removesuffix(".py").replace("-", "_"), directory / name)
    module = module_from_spec(spec)
    sys.modules[spec.name] = module  # dataclasses resolve their module through sys.modules
    spec.loader.exec_module(module)
    return module


def module_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def module_name(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


_SPACE = re.compile(r"\s*")
_TOKEN = re.compile(r"(?:«[^»]*»|[^\s«»/-])+")
_COMMENT_EDGE = re.compile(r"/-|-/")
_HEADER_WORDS = {"module", "prelude", "public", "meta"}


def header_import_edges(text: str, complete: bool) -> tuple[bool, list[tuple[str, bool, bool, bool]]] | None:
    """Parse a Lean header into `(is_module, [(module, is_public, is_meta, is_all), ...])`.

    Returns None when `text` is a prefix that ends before the header does. Comments are skipped,
    so a module docstring does not end the header here as it does in Lean: that can only add
    imports Lean rejects, which enlarges the importer closure but never shrinks it.
    """
    edges: list[tuple[str, bool, bool, bool]] = []
    is_module = False
    is_public = False
    is_meta = False
    is_all = False
    expecting_name = False
    position = 0
    while True:
        position = _SPACE.match(text, position).end()
        if position == len(text):
            return (is_module, edges) if complete else None
        if text.startswith("--", position):
            end = text.find("\n", position)
            if end == -1:
                return (is_module, edges) if complete else None
            position = end
            continue
        if text.startswith("/-", position):
            depth, position = 1, position + 2
            while depth:
                edge = _COMMENT_EDGE.search(text, position)
                if edge is None:
                    return (is_module, edges) if complete else None
                depth += 1 if edge.group() == "/-" else -1
                position = edge.end()
            continue
        token = _TOKEN.match(text, position)
        if token is None:
            return (is_module, edges)
        if token.end() == len(text) and not complete:
            return None
        position = token.end()
        word = token.group()
        if expecting_name:
            if word == "all":
                is_all = True
            else:
                edges.append((word.replace("«", "").replace("»", ""), is_public, is_meta, is_all))
                expecting_name = False
                is_public = is_meta = is_all = False
        elif word == "module":
            is_module = True
        elif word == "public":
            is_public = True
        elif word == "meta":
            is_meta = True
        elif word == "import":
            expecting_name = True
        elif word == "prelude":
            pass
        else:
            return (is_module, edges)


def header_imports(text: str, complete: bool) -> list[str] | None:
    """Modules named by `import` in a Lean header (`module`, `prelude`, `[public] [meta] import [all] M`)."""
    parsed = header_import_edges(text, complete)
    return None if parsed is None else [name for name, *_ in parsed[1]]


def read_import_edges(read: Callable[[int | None], bytes]) -> tuple[bool, list[tuple[str, bool, bool, bool]]]:
    head = read(HEADER_PREFIX)
    found = header_import_edges(head.decode("utf-8", "replace"), complete=len(head) < HEADER_PREFIX)
    if found is None:
        found = header_import_edges(read(None).decode("utf-8", "replace"), complete=True)
    return found


def file_import_edges(path: Path) -> tuple[bool, list[tuple[str, bool, bool, bool]]]:
    def read(size):
        with path.open("rb") as stream:
            return stream.read(size if size is not None else -1)

    return read_import_edges(read)


def read_imports(read: Callable[[int | None], bytes]) -> list[str]:
    return [name for name, *_ in read_import_edges(read)[1]]


def file_imports(path: Path) -> list[str]:
    return [name for name, *_ in file_import_edges(path)[1]]


class Phase(NamedTuple):
    name: str
    run: Callable[[Context], None]


@dataclass
class Context:
    root: Path
    policy: str
    selected: dict
    official: object  # TauCetiTools' local_checks module, materialized for this project
    env: dict
    work: Path
    build_scope: int = 0
    full_affected: int = 0
    build_waves: int = 0

    @property
    def merge_base(self) -> str:
        return self.selected["merge_base"]

    @property
    def library(self) -> str:
        return self.official.LEAN_ROOT.replace(".", "/")

    @property
    def modules(self) -> list[str]:
        return self.selected["modules"]

    @property
    def deleted(self) -> list[str]:
        """Library modules the change deletes, the old end of a rename included."""
        return self.selected.get("deleted", [])

    @cached_property
    def deleted_importers(self) -> list[str]:
        """Surviving modules that imported a deleted module at the merge base."""
        gone = set(self.deleted)
        return sorted(m for m, imports in self.base_graph.items() if m not in gone and gone.intersection(imports))

    def git(self, *args: str) -> bytes:
        return self.official.git(self.root, *args)

    @cached_property
    def modules_file(self) -> Path:
        path = self.work / "modules.txt"
        path.write_text("".join(module + "\n" for module in self.modules))
        return path

    @cached_property
    def changed_paths_file(self) -> Path:
        path = self.work / "changed-paths.txt"
        path.write_text("".join(name + "\n" for name in self.selected["changed"]))
        return path

    @cached_property
    def base_paths(self) -> frozenset[str]:
        raw = self.git("ls-tree", "-r", "--name-only", "-z", self.merge_base)
        return frozenset(p.decode(errors="surrogateescape") for p in raw.split(b"\0") if p)

    @cached_property
    def base_sources(self) -> list[str]:
        """Every library source at the merge base, root module included."""
        prefix = self.library + "/"
        return sorted(
            p for p in self.base_paths if p == self.library + ".lean" or (p.startswith(prefix) and p.endswith(".lean"))
        )

    def base_tree(self, paths) -> Path:
        """A new directory holding `paths` as they are at the merge base; paths absent there are left out."""
        directory = Path(tempfile.mkdtemp(prefix="base-", dir=self.work))
        present = sorted(set(paths) & self.base_paths)
        if present:
            archive = self.git("archive", self.merge_base, "--", *present)
            subprocess.run(["tar", "-xf", "-", "-C", str(directory)], input=archive, check=True)
        return directory

    def classify_edges(self, is_module: bool, edges: list[tuple[str, bool, bool, bool]]) -> list:
        """Compact `[prop_imports, priv_imports, all_imports]` filtered to this library.

        Mirrors Lake's `ModuleImportInfo.addImport`:
        - `prop`: edges that propagate transitively (`public`, `meta`, `import all`, or any import of a non-module).
        - `priv`: plain private non-meta, non-all imports of a `module` file (do not enter `transTrace`).
        - `all`: edges that observe `.olean.private` (`import all`, or any import of a non-module).
        """
        root = self.official.LEAN_ROOT
        prop: set[str] = set()
        priv: set[str] = set()
        imp_all: set[str] = set()
        for name, is_pub, is_meta, is_all in edges:
            if not (name == root or name.startswith(root + ".")):
                continue
            if (not is_module) or is_all:
                imp_all.add(name)
                prop.add(name)
            elif is_pub or is_meta:
                prop.add(name)
            else:
                priv.add(name)
        priv -= prop
        return [sorted(prop), sorted(priv), sorted(imp_all)]

    @cached_property
    def base_graph_edges(self) -> dict[str, list]:
        """Typed library imports `[prop, priv, all]` of every merge-base source, cached by Git tree."""
        trees = self.git("rev-parse", f"{self.merge_base}:{self.library}", f"{self.merge_base}:{self.library}.lean")
        cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "leanmr" / "import-graph"
        path = cache / ("v2-" + hashlib.sha256(trees).hexdigest()[:32] + ".json")
        try:
            return json.loads(path.read_text())
        except (OSError, ValueError):
            pass
        changed = set(self.selected["changed"])
        graph = {}
        for source in self.base_sources:
            if source in changed:
                blob = self.git("show", f"{self.merge_base}:{source}")
                is_mod, edges = read_import_edges(lambda size, blob=blob: blob if size is None else blob[:size])
            else:
                is_mod, edges = file_import_edges(self.root / source)
            graph[module_name(source)] = self.classify_edges(is_mod, edges)
        cache.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=cache, suffix=".tmp", delete=False) as stream:
            json.dump(graph, stream)
        os.replace(stream.name, path)
        for stale in sorted(cache.glob("*.json"), key=lambda p: p.stat().st_mtime)[:-GRAPH_CACHE_ENTRIES]:
            stale.unlink(missing_ok=True)
        return graph

    @cached_property
    def base_graph(self) -> dict[str, list[str]]:
        """Library imports of every merge-base source."""
        return {mod: sorted(set(entry[0]) | set(entry[1])) for mod, entry in self.base_graph_edges.items()}

    def library_imports(self, imports: list[str]) -> list[str]:
        root = self.official.LEAN_ROOT
        return sorted({name for name in imports if name == root or name.startswith(root + ".")})

    @cached_property
    def current_importers(self) -> tuple[dict[str, list[str]], dict[str, list[str]], dict[str, list[str]]]:
        """Reverse import maps `(prop_imp, priv_imp, all_imp)` reflecting the current working tree."""
        graph = dict(self.base_graph_edges)
        for module in self.deleted:
            graph.pop(module, None)
        for module in self.modules:
            is_mod, edges = file_import_edges(self.root / module_path(module))
            graph[module] = self.classify_edges(is_mod, edges)
        prop_imp: dict[str, list[str]] = {}
        priv_imp: dict[str, list[str]] = {}
        all_imp: dict[str, list[str]] = {}
        for module, entry in graph.items():
            prop, priv, imp_all = entry
            for dep in prop:
                prop_imp.setdefault(dep, []).append(module)
            for dep in priv:
                priv_imp.setdefault(dep, []).append(module)
            for dep in imp_all:
                all_imp.setdefault(dep, []).append(module)
        return prop_imp, priv_imp, all_imp

    @cached_property
    def affected_modules(self) -> list[str]:
        """The changed modules and every module that imports one of them or a deleted one, transitively."""
        prop_imp, priv_imp, _ = self.current_importers
        affected = set(self.modules) | set(self.deleted)
        queue = deque(affected)
        while queue:
            cur = queue.popleft()
            for importer in (*prop_imp.get(cur, ()), *priv_imp.get(cur, ())):
                if importer not in affected:
                    affected.add(importer)
                    queue.append(importer)
        return sorted(affected - set(self.deleted))


SCOPED_HEADER_MAIN = """
/-- `officialMain`, auditing only the sources listed in the file named by `LEANMR_CHANGED_SOURCES`
against the complete inventory. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let sources : Array Source ← IO.ofExcept <| (Json.parse input).bind fromJson?
  let inventory := sources.foldl (fun names source =>
    names.insert <| source.components.foldl Name.str .anonymous) ({} : Std.HashSet Name)
  let some listing ← IO.getEnv "LEANMR_CHANGED_SOURCES"
    | throw <| IO.userError "LEANMR_CHANGED_SOURCES is unset"
  let changed := (← IO.FS.lines listing).foldl (·.insert ·) ({} : Std.HashSet String)
  let mut found := #[]
  for source in sources do
    if changed.contains source.file then
      found := found ++ (← problems source inventory)
  IO.println (toJson ({ checked := sources.size, problems := found } : Report)).compress
"""


def check_imports(ctx: Context) -> None:
    """check-imports.py on the full inventory, with its header driver auditing only the changed sources.

    The driver judges each source by its own text and the inventory's module names. An unchanged
    source has its merge-base text, and the inventory only loses the modules the change deletes,
    so an unchanged source passes as it passed on the base unless it imported one of those: such
    sources are audited too. The driver is the official one with a `main` that skips the rest, so
    `problems` itself is not copied.
    """
    official = ctx.official.SCRIPTS / "ImportHeaders.lean"
    text = official.read_text()
    renamed = text.replace("\ndef main : IO Unit := do\n", "\ndef officialMain : IO Unit := do\n")
    if renamed.count("\ndef officialMain") != 1:
        ctx.official.run("check-imports.py", "--root", ctx.root)  # an unknown driver shape: audit everything
        return
    driver = ctx.work / "ImportHeadersScoped.lean"
    driver.write_text(renamed + SCOPED_HEADER_MAIN)
    listing = ctx.work / "changed-sources.txt"
    audited = sorted({*ctx.modules, *ctx.deleted_importers})
    listing.write_text("".join(str(ctx.root / module_path(module)) + "\n" for module in audited))
    env = {**os.environ, "LEANMR_CHANGED_SOURCES": str(listing)}
    ctx.official.run("check-imports.py", "--root", ctx.root, "--driver", driver, env=env)


def sources(ctx: Context) -> None:
    official = ctx.official
    check_imports(ctx)
    paths = sorted(ctx.root / module_path(module) for module in ctx.modules)
    if paths:
        official.run("check_source_options.py", *paths)
    for path in paths:
        if BOUNDARY.search(path.read_text()):
            raise official.Violation(f"{path}: library sources must not import roadmap/review modules")
    official.diff_guards(ctx.root, ctx.selected)
    print("local-sources: PASS", flush=True)


def _readonly_cache_env(env: dict) -> dict:
    """Keep Lake's artifact cache readable (restores/unpacks CI caches) without writing back to it.

    In Lake v4.37, leaving `LAKE_ARTIFACT_CACHE` unset makes `isArtifactCacheReadable` default to
    `true` while `isArtifactCacheWritable` defaults to `false`. That stops Lake from `chmod`ing
    and copying read-only shared Mathlib files into the OverlayFS upper layer and
    `LAKE_CACHE_DIR/artifacts/`, and stops unpacked CI `.ltar` outputs from duplicating into the
    private cache. Explicit opt-outs (`0`/`false`/`no`/`off`) and `TAUCETI_VERIFY_CACHE_WRITABLE=1`
    are honored unchanged.
    """
    out = dict(env)
    if out.get("TAUCETI_VERIFY_CACHE_WRITABLE", "").strip().lower() in ("1", "true", "yes", "on"):
        return out
    val = out.get("LAKE_ARTIFACT_CACHE")
    if val is not None and val.strip().lower() not in ("0", "false", "no", "off", ""):
        out.pop("LAKE_ARTIFACT_CACHE", None)
    return out


def _load_ci_dep_hashes(env: dict, library: str) -> frozenset[str]:
    """Input hashes published in CI revision maps under `LAKE_CACHE_DIR`."""
    cache_dir = env.get("LAKE_CACHE_DIR")
    if not cache_dir:
        return frozenset()
    rev_dir = Path(cache_dir) / "revisions" / library
    if not rev_dir.is_dir():
        return frozenset()
    try:
        maps = sorted(rev_dir.glob("*.jsonl"), key=lambda p: p.stat().st_mtime, reverse=True)
    except OSError:
        return frozenset()
    hashes: set[str] = set()
    for path in maps:
        try:
            text = path.read_text(encoding="utf-8")
        except OSError:
            continue
        for line in text.splitlines()[1:]:
            # Fast path for standard Lake revision map rows: ["<16-hex>","<archive>.ltar"]
            if len(line) >= 20 and line[0] == "[" and line[1] == '"' and line[18] == '"':
                hashes.add(line[2:18])
                continue
            if not line.strip():
                continue
            try:
                row = json.loads(line)
            except ValueError:
                continue
            if isinstance(row, list) and len(row) >= 1 and isinstance(row[0], str):
                hashes.add(row[0])
    return frozenset(hashes)


def _trace_signatures(root: Path, module: str, ci_hashes: frozenset[str]) -> tuple[bool, tuple | None, tuple | None]:
    """Return `(is_ci_restored, pub_sig, full_sig)` from a module's checkout `.trace` file.

    `pub_sig` covers `(olean, ir.sig, ir)` — everything observed by plain, `public`, and `meta`
    importers (`artsTrace`, `metaArtsTrace`, `irSigArtsTrace`).
    `full_sig` additionally includes `(olean.server, olean.private)` for `import all` / non-modules.
    """
    trace_path = root / ".lake/build/lib/lean" / (module.replace(".", "/") + ".trace")
    try:
        row = json.loads(trace_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False, None, None
    dep_hash = row.get("depHash")
    out = row.get("outputs")
    if not isinstance(dep_hash, str) or not isinstance(out, dict):
        return False, None, None
    oleans = out.get("o")
    if not isinstance(oleans, list) or not oleans:
        return False, None, None
    olean = oleans[0]
    olean_server = oleans[1] if len(oleans) > 1 else None
    olean_private = oleans[2] if len(oleans) > 2 else None
    ir_sig = out.get("rs")
    ir = out.get("r")
    pub_sig = (olean, ir_sig, ir)
    full_sig = (olean, olean_server, olean_private, ir_sig, ir)
    # A trace came straight from CI iff its depHash is in CI's revision maps AND either Lake
    # restored it via `writeFetchTrace` ("l" in outputs) or `leantar -x` unpacked it (stripped of
    # local `buildAction` keys "inputs"/"log"/"synthetic").
    is_ci = dep_hash in ci_hashes and (
        out.get("l") is not None or not any(k in row for k in ("inputs", "log", "synthetic"))
    )
    return is_ci, pub_sig, full_sig


def _expand_wave(
    pub_seeds: set[str],
    all_seeds: set[str],
    already: set[str],
    prop_imp: dict[str, list[str]],
    priv_imp: dict[str, list[str]],
    all_imp: dict[str, list[str]],
) -> tuple[set[str], set[str]]:
    """Expand one wave: transitive `prop` closure + 1 hop of plain-private `boundary` leaves."""
    pub_wave: set[str] = set()
    queue: deque[str] = deque()
    for seed in pub_seeds:
        for imp in prop_imp.get(seed, ()):
            if imp not in already and imp not in pub_wave:
                pub_wave.add(imp)
                queue.append(imp)
    for seed in all_seeds:
        for imp in all_imp.get(seed, ()):
            if imp not in already and imp not in pub_wave:
                pub_wave.add(imp)
                queue.append(imp)
    while queue:
        cur = queue.popleft()
        for imp in prop_imp.get(cur, ()):
            if imp not in already and imp not in pub_wave:
                pub_wave.add(imp)
                queue.append(imp)
    boundary: set[str] = set()
    for src in pub_seeds | pub_wave:
        for imp in priv_imp.get(src, ()):
            if imp not in already and imp not in pub_wave:
                boundary.add(imp)
    return pub_wave, boundary


def _probes(
    ctx: Context,
    unknown: set[str],
    already: set[str],
    prop_imp: dict[str, list[str]],
    priv_imp: dict[str, list[str]],
    all_imp: dict[str, list[str]],
) -> dict[str, set[str]]:
    """A few direct importers that together show whether `unknown` modules changed, each with those it shows it for.

    CI's outputs of the `unknown` modules were not in this checkout, so there is nothing to compare the rebuilt ones
    with. But Lake takes an importer from CI's cache only when the hash of all its inputs is one CI had, and what an
    importer sees of the module is one of them: one importer from CI's cache settles it, and the others with all that
    imports them need not even be unpacked. `import all` sees more than other imports, so where a module has such
    importers only they count. A `meta import` sees the compiled code too, which the import graph does not tell
    apart: with one in the library there are no probes.
    """
    pattern = rf"^(public )?meta import (all )?{re.escape(ctx.official.LEAN_ROOT)}([.]|$)"
    command = ["git", "grep", "-qE", pattern, "--", ctx.library]
    try:
        if subprocess.call(command, cwd=ctx.root, stderr=subprocess.DEVNULL) != 1:
            return {}  # there are some, or git cannot tell
    except OSError:
        return {}
    shows: dict[str, set[str]] = {}
    for mod in unknown:
        candidates = [imp for imp in all_imp.get(mod, ()) if imp not in already] or [
            imp for imp in (*prop_imp.get(mod, ()), *priv_imp.get(mod, ())) if imp not in already
        ]
        for imp in candidates:
            shows.setdefault(imp, set()).add(mod)
    left = set().union(*shows.values()) if shows else set()
    chosen: dict[str, set[str]] = {}
    while left:
        best = max(shows, key=lambda imp: (len(shows[imp] & left), imp))
        chosen[best] = shows[best]
        left -= shows[best]
    return chosen


def _kill_switch_homes() -> list[str]:
    """The operator's login home (from the password database) and the current HOME."""
    homes = [os.path.expanduser("~")]
    try:
        import pwd

        homes.insert(0, pwd.getpwuid(os.getuid()).pw_dir)
    except (ImportError, KeyError):
        pass
    return homes


def _inert_cutoff(ctx: Context, affected: list[str]) -> bool:
    """Home-layer interface-preserving cutoff: True iff the importer waves can be safely skipped.

    A change cannot affect importers when every modified existing module preserves its public
    interface (leanboost.interface: no removed/changed line, and every addition provably outside the
    interface -- a complete new declaration with no global attribute, inserted between declarations,
    that existing code does not refer to). Then the whole importer closure is rebuilt for nothing, so
    we build only the changed+new modules and skip it. New files have no base
    importers (safe by construction); a deletion is never skippable. Logs the verdict either way.

    Mode (env LEANMR_VERIFY_INERT_CUTOFF, default "on"): "on" skips importers on a preserving verdict,
    "shadow" only logs, "off" disables. No-restart kill switch: create ~/.leanmr-no-inert-cutoff in the
    operator's login home (the verify run's own HOME may be an isolated one, so both are checked).
    FAIL-CLOSED: any error returns False (build the full closure) -- a skip is only ever taken on a
    positive, error-free verdict.
    """
    mode = (ctx.env.get("LEANMR_VERIFY_INERT_CUTOFF") or "on").strip().lower()
    if any(os.path.exists(os.path.join(home, ".leanmr-no-inert-cutoff")) for home in _kill_switch_homes()):
        mode = "off"
    if mode == "off":
        return False
    try:
        from leanboost.interface import change_interface_delta

        existing = [m for m in ctx.modules if module_path(m) in ctx.base_paths]
        new_files = [m for m in ctx.modules if module_path(m) not in ctx.base_paths]
        mods = {}
        for m in existing:
            p = module_path(m)
            base_src = ctx.git("show", f"{ctx.merge_base}:{p}").decode("utf-8", "replace")
            new_src = (ctx.root / p).read_text(encoding="utf-8", errors="replace")
            mods[m] = (base_src, new_src)
        verdict = change_interface_delta(mods)
        inert = (not verdict.changed) and not ctx.deleted
        importers = max(len(affected) - len(ctx.modules), 0)
        tag = "" if mode == "on" else "(shadow)"
        if inert:
            verb = "skip" if mode == "on" else "would skip"
            print(
                f"inert-cutoff{tag}: INERT -- {verb} ~{importers} importer module(s); "
                f"build only {len(ctx.modules)} changed+new (existing={len(existing)}, new={len(new_files)})",
                flush=True,
            )
        else:
            if ctx.deleted:
                why = f"deletion of {len(ctx.deleted)} module(s)"
            else:
                why = "; ".join(f"{m}: {v.reason()}" for m, v in verdict.per_module.items() if v.changed)
            print(f"inert-cutoff{tag}: non-inert ({importers} importers would still build) -- {why}", flush=True)
        return inert and mode == "on"
    except Exception as exc:
        print(f"inert-cutoff: skipped ({type(exc).__name__}: {exc}) -- building full closure", flush=True)
        return False


def _remote_after(env: dict) -> float | None:
    """Seconds a build may run here before the round's remote server takes it over: 0, the default, sends it there at
    once; None (`off`) keeps every build here."""
    value = (env.get("LEANMR_VERIFY_REMOTE_AFTER") or "").strip().lower()
    if value in ("off", "no", "false", "never"):
        return None
    try:
        return max(0.0, float(value or REMOTE_AFTER_SECONDS))
    except ValueError:
        return REMOTE_AFTER_SECONDS


def _remote_session(env: dict) -> Path | None:
    """The round's leanboost session when it runs Lean on a remote server."""
    directory = env.get("LEANMR_SESSION_DIR")
    if not directory:
        return None
    try:
        from leanboost.session import session_rpc

        return Path(directory) if session_rpc(Path(directory), {"op": "ping"}, 5.0).get("engine") == "remote" else None
    except Exception:
        return None  # no session, or a leanboost without one: build here


def _stop_build(proc: subprocess.Popen) -> None:
    """Stop `lake build` and the Lean processes under it. Lake takes a module as built only once its trace is
    written, after all its outputs, so the next build compiles what this one was compiling."""
    todo, tree = [proc.pid], []
    while todo:
        pid = todo.pop()
        tree.append(pid)
        for listing in Path(f"/proc/{pid}/task").glob("*/children"):
            try:
                todo += map(int, listing.read_text().split())
            except OSError:
                continue
    for pid in tree:  # Lake first, so that it starts nothing else
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            continue
    proc.wait()


def _build_on_remote(ctx: Context, targets: list[str], session: Path) -> None:
    """Have the remote server build `targets` and put the outputs into this checkout's Lake cache. It gets what was
    compiled here so far, and nothing is compiled here until it is done."""
    from leanboost.session import session_rpc

    print(f"leanmr-verify: the remote server builds {len(targets)} module(s)", flush=True)
    began = time.monotonic()
    request = {"op": "build", "targets": targets, "base": ctx.merge_base, "timeout": REMOTE_BUILD_SECONDS}
    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
        reply = pool.submit(session_rpc, session, request, REMOTE_BUILD_SECONDS + 900.0)
        while True:
            try:
                result = reply.result(timeout=60.0)
                break
            except concurrent.futures.TimeoutError:
                if reply.done():  # the request itself timed out
                    result = {"error": "no answer from the session"}
                    break
                print(f"leanmr-verify: remote build running for {time.monotonic() - began:.0f}s", flush=True)
            except Exception as exc:
                result = {"error": f"{type(exc).__name__}: {exc}"}
                break
    if result.get("ok"):
        print(
            f"leanmr-verify: remote build finished in {time.monotonic() - began:.0f}s: {result.get('built')} compiled, "
            f"{result.get('sent', 0)} already compiled here, {result.get('installed')} fetched; Lake checks them here",
            flush=True,
        )
    else:
        print(f"leanmr-verify: no remote build ({result.get('error')}); building here", flush=True)


def lake_build(ctx: Context, targets: list[str], env: dict) -> None:
    """`lake build --iofail` of these targets, or of the default ones when there are none.

    With a remote server in the round, it compiles them (`LEANMR_VERIFY_REMOTE_AFTER` lets a build run here for some
    seconds first, or `off` keeps it here). The remote only fills the Lake cache: the build here that follows gives the
    verdict and the messages, and compiles whatever the remote did not deliver."""
    command = ["lake", "build", "--iofail", *targets]
    env = {**env, "LEANMR_LAKE": "real"}  # the round's own `lake` only checks
    after = _remote_after(env)
    session = _remote_session(env) if targets and after is not None else None
    if session is not None and not after:
        _build_on_remote(ctx, targets, session)
    elif session is not None:
        proc = subprocess.Popen(command, env=env)
        try:
            code = proc.wait(timeout=after)
        except subprocess.TimeoutExpired:
            _stop_build(proc)
            _build_on_remote(ctx, targets, session)
        except BaseException:
            _stop_build(proc)
            raise
        else:
            if code:
                raise subprocess.CalledProcessError(code, command)
            return
    subprocess.run(command, env=env, check=True)


def build(ctx: Context) -> None:
    """Build the changed modules and affected importers using module-system wave early-cutoff.

    Plain private imports in Lean 4.37 `module` files do not enter `transTrace`, so a downstream
    importer of a private-import leaf can only be affected if that leaf's own `(olean, ir.sig, ir)`
    interface actually changes relative to CI. Building wave-by-wave avoids asking Lake to resolve
    and unpack thousands of untouched downstream import closures.
    """
    affected = ctx.affected_modules
    ctx.full_affected = len(affected)
    if ctx.modules and len(affected) > len(ctx.modules) and _inert_cutoff(ctx, affected):
        # Interface-preserving change: importers are provably unaffected -> build only changed+new,
        # skip the whole importer closure.
        build_env = _readonly_cache_env(ctx.env)
        targets = ["+" + module for module in ctx.modules]
        ctx.build_scope = len(ctx.modules)
        ctx.build_waves = 1
        lake_build(ctx, targets, build_env)
        return
    if not affected:
        ctx.build_scope = 0
        ctx.build_waves = 0
        return
    build_env = _readonly_cache_env(ctx.env)
    use_waves = build_env.get("LEANMR_VERIFY_WAVES", "1").strip().lower() not in ("0", "false", "no", "off") and len(
        affected
    ) > len(ctx.modules)
    if not use_waves:
        ctx.build_scope = len(affected)
        ctx.build_waves = 1
        targets = ["+" + module for module in affected] if len(affected) <= MAX_TARGETS else []
        if not targets:
            require_space_for_full_build(ctx.root, ctx.library, build_env)
        lake_build(ctx, targets, build_env)
        return

    prop_imp, priv_imp, all_imp = ctx.current_importers
    ci_hashes = _load_ci_dep_hashes(build_env, ctx.library)
    already: set[str] = set()
    waves = 0

    def run_lake(modules: list[str]) -> None:
        targets = ["+" + module for module in modules]
        lake_build(ctx, targets, build_env)

    # Wave 0: build only the PR's changed modules first. With no changed module (a pure deletion)
    # there is nothing to build here, and an empty target list would make Lake build everything.
    wave0 = sorted(ctx.modules)
    pre_ci: dict[str, tuple[tuple, tuple]] = {}
    for mod in wave0:
        if module_path(mod) in ctx.base_paths:
            is_ci, pub_sig, full_sig = _trace_signatures(ctx.root, mod, ci_hashes)
            if is_ci and pub_sig is not None and full_sig is not None:
                pre_ci[mod] = (pub_sig, full_sig)
    if wave0:
        run_lake(wave0)
        waves += 1
    already.update(wave0)

    changed_pub: set[str] = set()
    changed_full: set[str] = set()
    for mod in wave0:
        if module_path(mod) not in ctx.base_paths:
            continue  # brand-new file: no merge-base importers outside ctx.modules
        is_ci, pub_sig, full_sig = _trace_signatures(ctx.root, mod, ci_hashes)
        if is_ci:
            continue
        prev = pre_ci.get(mod)
        if prev is None or pub_sig != prev[0]:
            changed_pub.add(mod)
        if prev is None or full_sig != prev[1]:
            changed_full.add(mod)
    # A deleted module's importers all change: they must now import something else, or fail.
    changed_pub.update(ctx.deleted)
    changed_full.update(ctx.deleted)

    # Downstream waves: expand public/meta/all closure + 1 plain-private boundary hop, stopping
    # whenever boundary modules hit CI cache or keep byte-identical public interfaces.
    while changed_pub or changed_full:
        pub_wave, boundary = _expand_wave(changed_pub, changed_full, already, prop_imp, priv_imp, all_imp)
        wave = sorted(pub_wave | boundary)
        if not wave:
            break
        if len(already) + len(wave) > MAX_TARGETS:
            require_space_for_full_build(ctx.root, ctx.library, build_env)
            subprocess.run(["lake", "build", "--iofail"], env=build_env, check=True)
            waves += 1
            ctx.build_scope = len(affected)
            ctx.build_waves = waves
            return
        pre_bnd: dict[str, tuple[tuple, tuple]] = {}
        for mod in boundary:
            is_ci, pub_sig, full_sig = _trace_signatures(ctx.root, mod, ci_hashes)
            if is_ci and pub_sig is not None and full_sig is not None:
                pre_bnd[mod] = (pub_sig, full_sig)
        run_lake(wave)
        waves += 1
        already.update(wave)
        changed_pub = set()
        changed_full = set()
        unknown: set[str] = set()
        for mod in boundary:
            is_ci, pub_sig, full_sig = _trace_signatures(ctx.root, mod, ci_hashes)
            if is_ci:
                continue  # Lake restored directly from CI cache without compiling
            prev = pre_bnd.get(mod)
            if prev is None:
                unknown.add(mod)
                continue
            if pub_sig != prev[0]:
                changed_pub.add(mod)
            if full_sig != prev[1]:
                changed_full.add(mod)
        if unknown:
            probes = _probes(ctx, unknown, already, prop_imp, priv_imp, all_imp)
            if probes:
                print(
                    f"leanmr-verify: {len(probes)} module(s) show whether {len(unknown)} rebuilt one(s) changed for "
                    "their importers",
                    flush=True,
                )
                run_lake(sorted(probes))
                waves += 1
                same = {probe for probe in probes if _trace_signatures(ctx.root, probe, ci_hashes)[0]}
                # A probe that is not CI's goes into the next wave: its own importers have to follow it.
                already.update(same)
                for probe in same:
                    unknown -= probes[probe]
            changed_pub |= unknown
            changed_full |= unknown

    ctx.build_scope = len(already)
    ctx.build_waves = waves


def shims(ctx: Context) -> None:
    """local_checks.shims with a base root of only the files the script reads, and --changed-paths."""
    manifest = ctx.root / ctx.library / "mathlib-shims.json"
    relative = manifest.relative_to(ctx.root).as_posix()
    if relative not in ctx.base_paths:
        ctx.official.shims(ctx.root, ctx.selected, ctx.policy)  # no base registry: no base tree to read
        return
    script = load_script(ctx.official.SCRIPTS, "check-expired-mathlib-shims.py")
    baseline = ctx.git("show", f"{ctx.merge_base}:{relative}")
    (ctx.work / "base-registry.json").write_bytes(baseline)
    try:
        groups = script.load_registry(ctx.work / "base-registry.json", ctx.root, require_sources=False)
    except ValueError:
        groups = ()  # the script reports the malformed registry itself
    # The ratchet reads a base source only when the current tree lacks it.
    registered = {source.as_posix() for group in groups for source in group.sources}
    base = ctx.base_tree(p for p in registered if not (ctx.root / p).is_file())
    (base / "mathlib-shims.json").write_bytes(baseline)
    # A scoped change leaves the Lake pins alone under the ordinary policy, so the official adds --only-new.
    ctx.official.run(
        "check-expired-mathlib-shims.py",
        *("--repo-root", ctx.root, "--manifest", manifest, "--fail-on-available"),
        *("--base-manifest", base / "mathlib-shims.json", "--base-root", base, "--only-new"),
        *("--changed-paths", ctx.changed_paths_file),
    )


def axioms(ctx: Context) -> None:
    ctx.official.run("local_axioms.py", "--modules", ctx.modules_file, "--root", ctx.official.LEAN_ROOT, env=ctx.env)


def module_system(ctx: Context) -> None:
    script = HERE / "ModuleSystemScoped.lean"
    subprocess.run(["lake", "env", "lean", "--run", str(script), str(ctx.modules_file)], env=ctx.env, check=True)


def lint_env(ctx: Context) -> dict:
    return {**ctx.env, "LINT_CHANGED_ONLY": "1", "LINT_ONLY_MODULES": str(ctx.modules_file)}


def _run_captured(
    ctx: Context,
    name: str,
    *args,
    env: dict | None = None,
    procs: list[subprocess.Popen] | None = None,
    procs_lock: threading.Lock | None = None,
) -> tuple[bytes, bytes]:
    """Run an official TauCetiTools script while capturing stdout/stderr for deterministic replay."""
    command = [sys.executable] if name.endswith(".py") else ["bash", "-o", "pipefail"]
    return _captured([*command, str(ctx.official.SCRIPTS / name), *map(str, args)], env, procs, procs_lock)


def _captured(
    cmd: list[str],
    env: dict | None = None,
    procs: list[subprocess.Popen] | None = None,
    procs_lock: threading.Lock | None = None,
) -> tuple[bytes, bytes]:
    proc = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if procs is not None and procs_lock is not None:
        with procs_lock:
            procs.append(proc)
    stdout, stderr = proc.communicate()
    if proc.returncode != 0:
        raise subprocess.CalledProcessError(proc.returncode, cmd, output=stdout, stderr=stderr)
    return stdout, stderr


def style(ctx: Context) -> None:
    ctx.official.run("lint-style.sh", env=lint_env(ctx))


def _style_captured(ctx: Context, procs: list[subprocess.Popen], lock: threading.Lock) -> tuple[bytes, bytes]:
    return _run_captured(ctx, "lint-style.sh", env=lint_env(ctx), procs=procs, procs_lock=lock)


def _cached_mathlib_names(scripts: Path, cache: Path, manifest_key: str) -> set[str] | None:
    """The Mathlib namespace-name set `dot_notation_scoped.py` cached for this Mathlib pin, or None
    when it has not been computed yet. Keyed, like that cache, by the parser's bytes and the Python
    and Unicode versions, plus the merge-base manifest."""
    version = repr((sys.version_info[:2], unicodedata.unidata_version)).encode()
    digest = hashlib.sha256((Path(scripts) / "lean_source.py").read_bytes() + version).hexdigest()[:16]
    try:
        return set(json.loads((Path(cache) / f"namespaces-{digest}-{manifest_key}.json").read_text()))
    except (OSError, ValueError):
        return None


def _dot_notation_command(ctx: Context) -> tuple[list[str], tempfile.TemporaryDirectory | None]:
    """The dot-notation lint's command: `dot_notation_scoped.py` when the change leaves ownership
    alone, only adds to it, or only drops paths whose tail is not a Mathlib namespace name (which
    can change no finding); the official lint over the merge-base tree when it takes relevant
    ownership away."""
    lean_source = load_script(ctx.official.SCRIPTS, "lean_source.py")
    paths = [module_path(module) for module in (*ctx.modules, *ctx.deleted)]  # deletions change ownership too

    def owned(directory: Path):
        texts = {Path(p): (directory / p).read_text(errors="ignore") for p in paths if (directory / p).is_file()}
        return lean_source.own_declaration_paths(texts)

    baseline = ctx.root / "scripts/lint-dot-notation-baseline.txt"  # the project's policy file wins
    if not baseline.is_file():
        baseline = ctx.official.SCRIPTS / "lint-dot-notation-baseline.txt"
    library = ctx.root / ctx.library
    common = [
        "--baseline",
        baseline,
        "--mathlib-root",
        ctx.root / ".lake/packages/mathlib/Mathlib",
        "--source-root",
        library,
        "--context-cache",
        ctx.root / ".lake/dot-notation-context/context.json",
    ]
    official = [sys.executable, ctx.official.SCRIPTS / "lint-dot-notation.py"]
    base_owned, now_owned = owned(ctx.base_tree(paths)), owned(ctx.root)
    added, removed = now_owned - base_owned, base_owned - now_owned
    try:
        keys = ctx.git("rev-parse", f"{ctx.merge_base}:lake-manifest.json", f"{ctx.merge_base}:{ctx.library}").split()
    except subprocess.CalledProcessError:
        keys = None
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "leanmr" / "dot-notation"
    # Removed ownership can create a finding only for a path whose final component is a Mathlib
    # namespace name: `find_violations` flags a candidate only when its namespace is a Mathlib name
    # AND the path is not owned, so dropping a path whose tail is not such a name changes no finding
    # anywhere, and the scoped, changed-files-only check stays sound. This is judgeable only once the
    # Mathlib namespace set is cached (`dot_notation_scoped.py` writes it); a removal we cannot show
    # to be inert keeps the official whole-tree check.
    inert_removal = bool(removed) and keys is not None
    if inert_removal:
        names = _cached_mathlib_names(ctx.official.SCRIPTS, cache, keys[0].decode())
        inert_removal = names is not None and not any(path and path[-1] in names for path in removed)
    if keys is not None and (base_owned <= now_owned or inert_removal):
        args = [*common, "--only-modules", ctx.modules_file, "--base-source-root", library]
        scoped = [
            sys.executable,
            HERE / "dot_notation_scoped.py",
            ctx.official.SCRIPTS,
            cache,
            *(k.decode() for k in keys),
            json.dumps(sorted(map(list, added))),
            json.dumps(sorted(map(list, removed))),
        ]
        return [*map(str, scoped), "--", *map(str, args)], None
    if base_owned <= now_owned:
        # Ownership is unchanged or only added, but there is no merge-base key to cache against:
        # run the official lint over --only-modules, as before.
        args = [*common, "--only-modules", ctx.modules_file, "--base-source-root", library]
        return [*map(str, official), *map(str, args)], None
    if ctx.selected["mode"] != "scoped":
        return [*map(str, official), *map(str, common)], None
    tmp = tempfile.TemporaryDirectory(prefix="local-dot-notation-")
    directory = Path(tmp.name)
    archive = directory / "base.tar"
    archive.write_bytes(ctx.git("archive", ctx.merge_base, ctx.library))
    subprocess.run(["tar", "-xf", str(archive), "-C", str(directory)], check=True)
    args = [*common, "--only-modules", ctx.modules_file, "--base-source-root", directory / ctx.library]
    return [*map(str, official), *map(str, args)], tmp


def dot_notation(ctx: Context) -> None:
    """local_checks.dot_notation, with the current library standing in for the merge-base one when
    the change leaves ownership alone or only adds to it.

    The script reads the merge-base tree only to compare which namespaces TauCeti owns, a union
    over files. Unchanged files add the same paths to both sides, so when the changed files add the
    same paths before and after, the current tree compares equal exactly as the base tree would,
    and the whole library owns what it owned at the merge base (see `dot_notation_scoped.py`).

    When the changed files own more than they did (a new structure or class, the usual new PR), the
    official script checks every file. But a declaration is a finding only when its namespace path
    is NOT owned, so added ownership can only remove findings from unchanged files, and removed
    findings never fail the lint. The changed files are then checked against the merge-base
    ownership plus the added paths, which is the current library's ownership. Ownership a change
    takes away (a deleted or renamed type) can add findings anywhere: that keeps the full check.
    """
    cmd, tmp = _dot_notation_command(ctx)
    try:
        subprocess.run(cmd, check=True)
    finally:
        if tmp is not None:
            tmp.cleanup()


def _dot_notation_captured(ctx: Context, procs: list[subprocess.Popen], lock: threading.Lock) -> tuple[bytes, bytes]:
    cmd, tmp = _dot_notation_command(ctx)
    try:
        return _captured(cmd, procs=procs, procs_lock=lock)
    finally:
        if tmp is not None:
            tmp.cleanup()


def environment(ctx: Context) -> None:
    ctx.official.run("local_lint.py", "--modules", ctx.modules_file, env=lint_env(ctx))


def _environment_captured(ctx: Context, procs: list[subprocess.Popen], lock: threading.Lock) -> tuple[bytes, bytes]:
    return _run_captured(
        ctx, "local_lint.py", "--modules", ctx.modules_file, env=lint_env(ctx), procs=procs, procs_lock=lock
    )


# A lint that did not run: stopped, `local_lint.py`'s own error, or a program that is missing.
NO_VERDICT = (None, 75, 126, 127)


def _scripts_with(directory: Path, names: list[str]) -> dict[str, str]:
    """The scripts `names` and those they use, with their text: every file of the directory that
    a shell or Python one of them mentions outside a comment line."""
    files = {path.name: path for path in directory.iterdir() if path.is_file()}
    found: dict[str, str] = {}
    todo = list(names)
    while todo:
        name = todo.pop()
        if name in found:
            continue
        text = found[name] = files[name].read_text(encoding="utf-8")
        if not name.endswith((".sh", ".py")):
            continue
        words = set(re.findall(r"[\w.-]+", re.sub(r"(?m)^\s*#.*$", "", text)))
        todo += [other for other in files if other in words or (other.endswith(".py") and other[:-3] in words)]
    return found


def _remote_lints(ctx: Context, session: Path, procs: list[subprocess.Popen], lock: threading.Lock) -> dict[str, dict]:
    """The style check and the environment linters run on the round's remote server, which has the build's outputs:
    `{"style": {"rc", "seconds", "output"}, "environment": ...}`. One that is missing has to run here."""
    env = {
        "TAUCETI_PROJECT_ROOT": "{root}",
        "TAUCETI_TRUSTED_SCRIPTS": "{scripts}",
        "TAUCETI_LOCAL_LINT_CACHE": "{cache}/local-lint",
        "LINT_CHANGED_ONLY": "1",
        "LINT_ONLY_MODULES": "{scripts}/leanmr-modules.txt",
    }
    commands = {
        "style": ["bash", "-o", "pipefail", "{scripts}/lint-style.sh"],
        "environment": ["python3", "{scripts}/local_lint.py", "--modules", "{scripts}/leanmr-modules.txt"],
    }
    began = time.monotonic()
    try:
        scripts = _scripts_with(ctx.official.SCRIPTS, ["lint-style.sh", "local_lint.py", "LocalLint.lean"])
        scripts["leanmr-modules.txt"] = ctx.modules_file.read_text()
        request = {
            "op": "build",
            "targets": [f"+{module}" for module in ctx.modules],
            "base": ctx.merge_base,
            "timeout": REMOTE_LINT_SECONDS,
            "checks": {
                "scripts": scripts,
                "commands": [
                    {"name": name, "argv": argv, "env": env, "timeout": REMOTE_CHECK_SECONDS}
                    for name, argv in commands.items()
                ],
            },
        }
        command = [sys.executable, str(HERE / "remote_checks.py"), str(session), str(REMOTE_LINT_SECONDS + 300)]
        proc = subprocess.Popen(
            command, env=ctx.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
        )
        with lock:
            procs.append(proc)
        out, err = proc.communicate(json.dumps(request))
        if proc.returncode:
            raise ValueError((err.strip().splitlines() or [f"exit {proc.returncode}"])[-1])
        reply = json.loads(out)
        checks = {check["name"]: check for check in reply.get("checks") or []}
        if checks.keys() != commands.keys():
            raise ValueError(reply.get("error") or "the build there failed")
    except (OSError, ValueError, KeyError) as exc:
        print(f"leanmr-verify: no lint on the remote server ({exc}); running it here", flush=True)
        return {}
    for name, check in list(checks.items()):
        if check["rc"] in NO_VERDICT:
            why = check.get("error") or f"exit {check['rc']}: {check['output'].strip()[-300:]}"
            print(f"leanmr-verify: no {name} lint on the remote server ({why}); running it here", flush=True)
            del checks[name]
    if checks:
        seconds = time.monotonic() - began
        print(f"leanmr-verify: {' and '.join(checks)} lint ran on the remote server in {seconds:.1f}s", flush=True)
    return checks


def _lint_result(name: str, check: dict) -> tuple[bytes, bytes, float, Exception | None]:
    """A lint of the remote server in the form of one that ran here."""
    out, code = check["output"].encode(), check["rc"]
    return (
        out,
        b"",
        check["seconds"],
        subprocess.CalledProcessError(code, name, output=out, stderr=b"") if code else None,
    )


PHASES = (
    Phase("sources", sources),
    Phase("build", build),
    Phase("shim-expiry", shims),
    Phase("axioms", axioms),
    Phase("module-system", module_system),
    Phase("style", style),
    Phase("dot-notation", dot_notation),
    Phase("environment", environment),
)


def _replay_output(stdout: bytes | None, stderr: bytes | None) -> None:
    if stdout:
        sys.stdout.buffer.write(stdout)
        sys.stdout.buffer.flush()
    if stderr:
        sys.stderr.buffer.write(stderr)
        sys.stderr.buffer.flush()


def verify(ctx: Context) -> int:
    started = time.monotonic()
    timings: list[str] = []
    code = 75
    procs: list[subprocess.Popen] = []
    procs_lock = threading.Lock()

    def terminate_background() -> None:
        with procs_lock:
            for proc in procs:
                if proc.poll() is None:
                    proc.terminate()

    def timed_captured(fn):
        began = time.monotonic()
        try:
            out, err = fn(ctx, procs, procs_lock)
            return out, err, time.monotonic() - began, None
        except Exception as exc:
            return None, None, time.monotonic() - began, exc

    try:
        # Phase 1: fast source guards; also materializes cached files/properties before worker threads start.
        began = time.monotonic()
        try:
            sources(ctx)
        finally:
            timings.append(f"sources {time.monotonic() - began:.1f}")

        # Pre-materialize cached properties used by concurrent phases.
        _ = ctx.modules_file
        _ = ctx.changed_paths_file
        _ = ctx.base_paths

        # Run read-only style and dot-notation checks concurrently with build -> axioms -> module-system -> environment,
        # replaying captured output in exact canonical phase order. With a remote server in the round, style and
        # environment run there instead, both at once, as soon as the build is done.
        remote = _remote_session(ctx.env) if ctx.modules and _remote_after(ctx.env) is not None else None
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            style_fut = pool.submit(timed_captured, _style_captured) if remote is None else None
            dot_fut = pool.submit(timed_captured, _dot_notation_captured)
            lint_fut = None
            try:
                for name, fn in (
                    ("build", build),
                    ("shim-expiry", shims),
                    ("axioms", axioms),
                    ("module-system", module_system),
                ):
                    began = time.monotonic()
                    try:
                        fn(ctx)
                    finally:
                        timings.append(f"{name} {time.monotonic() - began:.1f}")
                    if name == "build" and remote is not None:
                        lint_fut = pool.submit(_remote_lints, ctx, remote, procs, procs_lock)
                lints = lint_fut.result() if lint_fut is not None else {}
                if style_fut is None and "style" not in lints:
                    style_fut = pool.submit(timed_captured, _style_captured)
                env_fut = pool.submit(timed_captured, _environment_captured) if "environment" not in lints else None
            except BaseException:
                terminate_background()
                raise

            for name, fut in (("style", style_fut), ("dot-notation", dot_fut), ("environment", env_fut)):
                out, err, elapsed, exc = _lint_result(name, lints[name]) if fut is None else fut.result()
                timings.append(f"{name} {elapsed:.1f}")
                if exc is not None:
                    terminate_background()
                    if isinstance(exc, subprocess.CalledProcessError):
                        _replay_output(exc.output, exc.stderr)
                    raise exc
                _replay_output(out, err)
        code = 0
    except subprocess.CalledProcessError as error:
        code = error.returncode
    except ctx.official.Violation as error:
        print(f"local-checks: {error}", file=sys.stderr, flush=True)
        code = 1
    except (OSError, ValueError) as error:
        print(f"local-checks: {error}", file=sys.stderr, flush=True)
    except Exception:
        traceback.print_exc()
        print("leanmr-verify: internal error; rerun the official tauceti-local-checks verify", file=sys.stderr)
    sys.stderr.flush()
    verdict = "PASS" if code == 0 else f"FAIL (exit {code})"
    scope_desc = (
        f"{ctx.build_scope}/{ctx.full_affected} in the build scope ({ctx.build_waves} wave(s))"
        if ctx.full_affected and ctx.build_scope != ctx.full_affected
        else f"{ctx.build_scope} in the build scope"
    )
    print(
        f"leanmr-verify: {verdict} in {time.monotonic() - started:.1f}s; {len(ctx.modules)} changed module(s), "
        f"{scope_desc}; {', '.join(timings)}",
        flush=True,
    )
    return code


def allow_deletions(official, root: Path, selected: dict) -> dict:
    """The official scope, kept scoped when its only reason for a full check is a deleted module.

    The official check verifies a deletion (the old end of a rename included) with the
    whole-library build, which unpacks every module's CI archive: about 37 GB on 2026-12-03. A
    deletion can only break the modules that imported it, and those are on the merge-base import
    graph: they join the build scope and the import-header audit, and any that still names the
    deleted module fails there. CI still runs the full checks.
    """
    if selected["mode"] != "full" or selected["policy"] != "ordinary":
        return selected
    rules = sys.modules[official.scope.__module__]  # the PINS and MODULE that produced `selected`
    deleted = []
    for name in selected["changed"]:
        if name in rules.PINS:
            return selected
        if name.endswith(".lean"):
            if not rules.MODULE.fullmatch(name):
                return selected
            if not (root / name).is_file():
                deleted.append(name)
    if not deleted:
        return selected
    return {
        **selected,
        "mode": "scoped",
        "reason": f"against {selected['merge_base']}; deleted: {', '.join(deleted)}",
        "deleted": [module_name(name) for name in deleted],
    }


# Unpacked CI outputs of one TauCeti module average 0.7 MiB (37 GB for 53k modules on 2026-12-03).
UNPACKED_MODULE_BYTES = 768 * 1024
FULL_BUILD_RESERVE_BYTES = 4 << 30


def require_space_for_full_build(root: Path, library: str, env: dict) -> None:
    """Refuse a whole-library build that would fill the disk.

    Lake unpacks every module's CI archive into `.lake/build`; a cold checkout needs tens of GB.
    Only modules without a `.olean` there still need space. `LEANMR_VERIFY_SPACE_CHECK=0` skips
    the check.
    """
    if env.get("LEANMR_VERIFY_SPACE_CHECK", "1").strip().lower() in ("0", "false", "no", "off"):
        return
    built = root / ".lake/build/lib/lean"
    sources = [*(root / library).rglob("*.lean"), root / (library + ".lean")]
    missing = sum(
        1
        for source in sources
        if source.is_file() and not (built / source.relative_to(root)).with_suffix(".olean").exists()
    )
    need = missing * UNPACKED_MODULE_BYTES + FULL_BUILD_RESERVE_BYTES
    free = shutil.disk_usage(root).free
    if free < need:
        raise OSError(
            f"the full-library build would unpack {missing} modules, about {need / 2**30:.1f} GiB with "
            f"headroom, but only {free / 2**30:.1f} GiB is free; not starting it. CI runs the full build "
            "on the PR. Free space, or set LEANMR_VERIFY_SPACE_CHECK=0 to build anyway."
        )


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase")
    parser.add_argument("--base", default=os.environ.get("TAUCETI_VERIFY_BASE"))
    parser.add_argument("--policy", default=os.environ.get("TAUCETI_VERIFY_POLICY", "ordinary"))
    parser.add_argument("--modules")
    parser.add_argument("--lint-modules")
    args, unknown = parser.parse_known_args(argv)
    if args.phase != "verify" or args.policy != "ordinary" or args.modules or args.lint_modules or unknown:
        run_official(argv)
    official = None
    try:
        official = import_shared("local_checks.py", "tauceti_local_checks")
        root = Path(os.environ.get("TAUCETI_PROJECT_ROOT") or checkout_root()).resolve()
        os.chdir(root)
        selected = allow_deletions(
            official, root, official.scope(root, args.base or official.local_main(root), args.policy)
        )
    except Exception:
        selected = {"mode": "unknown"}  # the official check reports the problem with its own exit code
    if selected["mode"] != "scoped":
        if official is not None:
            shutil.rmtree(official.SCRIPTS, ignore_errors=True)
        if selected["mode"] == "full":
            try:
                require_space_for_full_build(root, official.LEAN_ROOT.replace(".", "/"), os.environ)
            except OSError as error:
                print(f"scope: full: {selected['reason']}", flush=True)
                print(f"leanmr-verify: {error}", file=sys.stderr, flush=True)
                return 75
        run_official(argv)
    try:
        print(f"scope: {selected['mode']}: {selected['reason']}", flush=True)
        os.environ.update(TAUCETI_PROJECT_ROOT=str(root), TAUCETI_TRUSTED_SCRIPTS=str(official.SCRIPTS))
        env = _readonly_cache_env(os.environ)
        for key in ("AXIOMS_ONLY_MODULES", "LINT_ONLY_MODULES", "LINT_CHANGED_ONLY"):
            env.pop(key, None)  # ambient CI filters must not narrow the local contract
        with tempfile.TemporaryDirectory(prefix="leanmr-verify-") as work:
            return verify(Context(root, args.policy, selected, official, env, Path(work)))
    finally:
        shutil.rmtree(official.SCRIPTS, ignore_errors=True)


if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    raise SystemExit(main(sys.argv[1:]))
