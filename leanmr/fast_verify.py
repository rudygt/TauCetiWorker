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
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from collections import deque
from dataclasses import dataclass
from functools import cached_property
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from typing import Callable, NamedTuple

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


def header_imports(text: str, complete: bool) -> list[str] | None:
    """Modules named by `import` in a Lean header (`module`, `prelude`, `[public] [meta] import [all] M`).

    Returns None when `text` is a prefix that ends before the header does. Comments are skipped,
    so a module docstring does not end the header here as it does in Lean: that can only add
    imports Lean rejects, which enlarges the importer closure but never shrinks it.
    """
    imports: list[str] = []
    expecting_name = False
    position = 0
    while True:
        position = _SPACE.match(text, position).end()
        if position == len(text):
            return imports if complete else None
        if text.startswith("--", position):
            end = text.find("\n", position)
            if end == -1:
                return imports if complete else None
            position = end
            continue
        if text.startswith("/-", position):
            depth, position = 1, position + 2
            while depth:
                edge = _COMMENT_EDGE.search(text, position)
                if edge is None:
                    return imports if complete else None
                depth += 1 if edge.group() == "/-" else -1
                position = edge.end()
            continue
        token = _TOKEN.match(text, position)
        if token is None:
            return imports
        if token.end() == len(text) and not complete:
            return None
        position = token.end()
        word = token.group()
        if expecting_name:
            if word != "all":
                imports.append(word.replace("«", "").replace("»", ""))
                expecting_name = False
        elif word == "import":
            expecting_name = True
        elif word not in _HEADER_WORDS:
            return imports


def read_imports(read: Callable[[int | None], bytes]) -> list[str]:
    head = read(HEADER_PREFIX)
    found = header_imports(head.decode("utf-8", "replace"), complete=len(head) < HEADER_PREFIX)
    if found is None:
        found = header_imports(read(None).decode("utf-8", "replace"), complete=True)
    return found


def file_imports(path: Path) -> list[str]:
    def read(size):
        with path.open("rb") as stream:
            return stream.read(size if size is not None else -1)

    return read_imports(read)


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

    @property
    def merge_base(self) -> str:
        return self.selected["merge_base"]

    @property
    def library(self) -> str:
        return self.official.LEAN_ROOT.replace(".", "/")

    @property
    def modules(self) -> list[str]:
        return self.selected["modules"]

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

    @cached_property
    def base_graph(self) -> dict[str, list[str]]:
        """Library imports of every merge-base source, cached on disk by the library's Git tree."""
        trees = self.git("rev-parse", f"{self.merge_base}:{self.library}", f"{self.merge_base}:{self.library}.lean")
        cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "leanmr" / "import-graph"
        path = cache / (hashlib.sha256(trees).hexdigest()[:32] + ".json")
        try:
            return json.loads(path.read_text())
        except (OSError, ValueError):
            pass
        changed = set(self.selected["changed"])
        graph = {}
        for source in self.base_sources:
            if source in changed:
                blob = self.git("show", f"{self.merge_base}:{source}")
                imports = read_imports(lambda size, blob=blob: blob if size is None else blob[:size])
            else:
                imports = file_imports(self.root / source)
            graph[module_name(source)] = self.library_imports(imports)
        cache.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=cache, suffix=".tmp", delete=False) as stream:
            json.dump(graph, stream)
        os.replace(stream.name, path)
        for stale in sorted(cache.glob("*.json"), key=lambda p: p.stat().st_mtime)[:-GRAPH_CACHE_ENTRIES]:
            stale.unlink(missing_ok=True)
        return graph

    def library_imports(self, imports: list[str]) -> list[str]:
        root = self.official.LEAN_ROOT
        return sorted({name for name in imports if name == root or name.startswith(root + ".")})

    @cached_property
    def affected_modules(self) -> list[str]:
        """The changed modules and every module that imports one of them, transitively."""
        graph = dict(self.base_graph)
        for module in self.modules:
            graph[module] = self.library_imports(file_imports(self.root / module_path(module)))
        importers: dict[str, list[str]] = {}
        for module, imports in graph.items():
            for imported in imports:
                importers.setdefault(imported, []).append(module)
        affected = set(self.modules)
        queue = deque(affected)
        while queue:
            for importer in importers.get(queue.popleft(), ()):
                if importer not in affected:
                    affected.add(importer)
                    queue.append(importer)
        return sorted(affected)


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
    source has its merge-base text, and a scoped change deletes no module, so the names are a
    superset of the base's: an unchanged source passes as it passed on the base. The driver is
    the official one with a `main` that skips those sources, so `problems` itself is not copied.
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
    listing.write_text("".join(str(ctx.root / module_path(module)) + "\n" for module in ctx.modules))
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


def build(ctx: Context) -> None:
    """Build the changed modules and their importers: every other module's inputs match the green base."""
    affected = ctx.affected_modules
    ctx.build_scope = len(affected)
    if not affected:
        return
    targets = ["+" + module for module in affected] if len(affected) <= MAX_TARGETS else []
    subprocess.run(["lake", "build", "--iofail", *targets], env=ctx.env, check=True)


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
    cmd = [*command, str(ctx.official.SCRIPTS / name), *map(str, args)]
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


def _dot_notation_args(ctx: Context) -> tuple[list, tempfile.TemporaryDirectory | None]:
    """Build `lint-dot-notation.py` arguments, using the current tree as base when ownership is unchanged."""
    lean_source = load_script(ctx.official.SCRIPTS, "lean_source.py")
    paths = [module_path(module) for module in ctx.modules]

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
    if owned(ctx.base_tree(paths)) == owned(ctx.root):
        return [*common, "--only-modules", ctx.modules_file, "--base-source-root", library], None
    if ctx.selected["mode"] != "scoped":
        return common, None
    tmp = tempfile.TemporaryDirectory(prefix="local-dot-notation-")
    directory = Path(tmp.name)
    archive = directory / "base.tar"
    archive.write_bytes(ctx.git("archive", ctx.merge_base, ctx.library))
    subprocess.run(["tar", "-xf", str(archive), "-C", str(directory)], check=True)
    return [*common, "--only-modules", ctx.modules_file, "--base-source-root", directory / ctx.library], tmp


def dot_notation(ctx: Context) -> None:
    """local_checks.dot_notation, with the current library standing in for the merge-base one when
    the change leaves ownership alone.

    The script reads the merge-base tree only to compare which namespaces TauCeti owns, a union
    over files. Unchanged files add the same paths to both sides, so when the changed files add the
    same paths before and after, the current tree compares equal exactly as the base tree would.
    """
    args, tmp = _dot_notation_args(ctx)
    try:
        ctx.official.run("lint-dot-notation.py", *args)
    finally:
        if tmp is not None:
            tmp.cleanup()


def _dot_notation_captured(ctx: Context, procs: list[subprocess.Popen], lock: threading.Lock) -> tuple[bytes, bytes]:
    args, tmp = _dot_notation_args(ctx)
    try:
        return _run_captured(ctx, "lint-dot-notation.py", *args, procs=procs, procs_lock=lock)
    finally:
        if tmp is not None:
            tmp.cleanup()


def environment(ctx: Context) -> None:
    ctx.official.run("local_lint.py", "--modules", ctx.modules_file, env=lint_env(ctx))


def _environment_captured(ctx: Context, procs: list[subprocess.Popen], lock: threading.Lock) -> tuple[bytes, bytes]:
    return _run_captured(ctx, "local_lint.py", "--modules", ctx.modules_file, env=lint_env(ctx), procs=procs, procs_lock=lock)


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
        # replaying captured output in exact canonical phase order.
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            style_fut = pool.submit(timed_captured, _style_captured)
            dot_fut = pool.submit(timed_captured, _dot_notation_captured)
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
                env_fut = pool.submit(timed_captured, _environment_captured)
            except BaseException:
                terminate_background()
                raise

            for name, fut in (("style", style_fut), ("dot-notation", dot_fut), ("environment", env_fut)):
                out, err, elapsed, exc = fut.result()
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
    print(
        f"leanmr-verify: {verdict} in {time.monotonic() - started:.1f}s; {len(ctx.modules)} changed module(s), "
        f"{ctx.build_scope} in the build scope; {', '.join(timings)}",
        flush=True,
    )
    return code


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
        selected = official.scope(root, args.base or official.local_main(root), args.policy)
    except Exception:
        selected = {"mode": "unknown"}  # the official check reports the problem with its own exit code
    if selected["mode"] != "scoped":
        if official is not None:
            shutil.rmtree(official.SCRIPTS, ignore_errors=True)
        run_official(argv)
    try:
        print(f"scope: {selected['mode']}: {selected['reason']}", flush=True)
        os.environ.update(TAUCETI_PROJECT_ROOT=str(root), TAUCETI_TRUSTED_SCRIPTS=str(official.SCRIPTS))
        env = dict(os.environ)
        for key in ("AXIOMS_ONLY_MODULES", "LINT_ONLY_MODULES", "LINT_CHANGED_ONLY"):
            env.pop(key, None)  # ambient CI filters must not narrow the local contract
        with tempfile.TemporaryDirectory(prefix="leanmr-verify-") as work:
            return verify(Context(root, args.policy, selected, official, env, Path(work)))
    finally:
        shutil.rmtree(official.SCRIPTS, ignore_errors=True)

if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    raise SystemExit(main(sys.argv[1:]))
