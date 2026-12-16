"""Expand CI archives once, retaining private Lake metadata and native hash invalidation.

Only the host's fresh `lake cache get` manifest is published, never an agent's outputs.
Cooperative same-user workers share read-only files; this is not a security boundary.
Entry locks cover publication/hydration/eviction, not paid rounds. Lake's ordinary
read-only artifact hard links keep hydrated files alive independently of pool GC.
"""

from __future__ import annotations

import contextlib
import contextvars
import fcntl
import hashlib
import json
import math
import os
import pwd
import re
import resource
import shutil
import stat
import subprocess
import tempfile
import threading
import time
from pathlib import Path

from .config import log
from .paths import HERE
from .runtime_status import read_json

HASH = re.compile(r"[0-9a-f]{16}")
ARTIFACT = re.compile(r"[0-9a-f]{16}\.(?:ltar|olean(?:\.server|\.private)?|ilean|ir(?:\.sig)?|c|bc)")
SCHEMA = "2026-02-25"
MODES = ("upfront", "background", "on-demand")


class Unavailable(RuntimeError):
    """Shared preparation failed; continuing would leave this round with private copies."""


class SharedLinkUnavailable(Unavailable):
    """A hard link into or out of the pool failed. Copying instead would duplicate the bytes."""


class CorruptArchive(ValueError):
    def __init__(self, name):
        self.name = name
        super().__init__(f"CI archive hash mismatch: {name}")


def root(env=None):
    env = os.environ if env is None else env
    return Path(
        env.get("TAUCETI_BUILD_CACHE_ROOT") or (Path(pwd.getpwuid(os.getuid()).pw_dir) / ".cache/tauceti/builds")
    )


def lock_path(pool, key):
    namespace = "entry" if HASH.fullmatch(key) else key.split("-", 1)[0]
    return pool / "locks" / (namespace + "-" + hashlib.sha256(key.encode()).hexdigest()[:3] + ".lock")


@contextlib.contextmanager
def locked_all(pool, keys, *, deadline, shared=False):
    """Hold the exclusive locks of many keys: each shard once, in one global order.

    Keys share 4096 shards, so one batch often maps two keys to one shard; taking that shard
    twice through two descriptors would wait on itself, and unordered batches can form cycles.
    """
    with contextlib.ExitStack() as stack:
        for path in sorted({lock_path(pool, key) for key in keys}):
            stack.enter_context(_flock(path, deadline=deadline, shared=shared))
        yield


@contextlib.contextmanager
def _flock(path, *, deadline, shared=False):
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with path.open("a+") as stream:
        while True:
            try:
                fcntl.flock(stream, (fcntl.LOCK_SH if shared else fcntl.LOCK_EX) | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if deadline is None or time.monotonic() >= deadline:
                    raise
                time.sleep(0.2)
        yield


@contextlib.contextmanager
def locked(pool, key, *, readonly=False, deadline=None):
    """Exclusive entry lock; with a monotonic `deadline`, wait for it instead of failing at once."""
    directory = pool / "locks"
    path = lock_path(pool, key)
    if readonly and not path.exists():
        yield
        return
    if not readonly:
        directory.mkdir(parents=True, exist_ok=True, mode=0o700)
    with path.open("r" if readonly else "a+") as stream:
        while True:
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if deadline is None or time.monotonic() >= deadline:
                    raise
                time.sleep(0.2)
        yield


def atomic_json(path, value):
    # These are disposable cache indexes, not accounting/source records. Atomic rename
    # protects readers; fsync per module would serialize tens of thousands of writes.
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as out:
            temporary = Path(out.name)
            json.dump(value, out)
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)  # A failed write (ENOSPC) leaves no partial file.


class LinkDeferred(Unavailable):
    """A payload's source may still be written: spreading it now could spread later writes."""


def link(source, target, guard=None):
    """Hard-link, never copy: a copy would be a second private instance of shared bytes.

    A vanished source stays `FileNotFoundError` (a GC race the caller may treat as a miss).
    It only creates a new name (an existing target is kept). Build-output payloads pass a
    `canonical_store.Guard`, so a source open for writing, or changed since inspected, is never
    spread (`LinkDeferred`); seeded downloads and revision maps (metadata) pass none.
    """
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        if guard is not None:
            before = source.lstat()
            if not guard.link(source, before, target, recent_ok=True):
                raise LinkDeferred(f"{source} is in use or changed; not linking it into {target}")
            return
        os.link(source, target)
    except (FileExistsError, FileNotFoundError) as error:
        if isinstance(error, FileNotFoundError):
            raise
    except OSError as error:
        raise SharedLinkUnavailable(f"cannot hard-link {source} -> {target}: {error}") from error


TOOL_ATTEMPTS = 3
RETRY_TOOLS = contextvars.ContextVar("expanded_cache_retry_tools", default=False)


def run_tool(run, command, *, timeout, reset=None, **options):
    """Run one short toolchain helper; during `expand`, retry an expired deadline with a doubled one.

    These helpers (`lean --print-prefix`, the hash helper, `leantar`) normally finish within seconds.
    A host that was paused or is paging (a VM snapshot, a ballooned guest) can run past a deadline
    with nothing wrong, and failing expansion then throws away the hydration already done.
    `subprocess.run` kills the expired child, so a retry is safe; `reset` clears partial output
    first. Only expansion opts in (see `expand`): the canonical store's relinking budgets its own
    time. A helper that keeps expiring still fails, after the sum of the doubled deadlines.
    """
    attempts = TOOL_ATTEMPTS if RETRY_TOOLS.get() else 1
    for attempt in range(attempts):
        deadline = timeout * 2**attempt
        try:
            return run(command, timeout=deadline, **options)
        except subprocess.TimeoutExpired:
            if attempt + 1 == attempts:
                raise
            log(f"expanded cache: {Path(command[0]).name} exceeded {deadline:g}s; retrying with {deadline * 2:g}s")
            if reset is not None:
                reset()


def lean_prefix(cwd, env):
    return Path(
        run_tool(subprocess.check_output, ["lean", "--print-prefix"], timeout=10, cwd=cwd, env=env, text=True).strip()
    )


def native(cwd, env, pool):
    clean = dict(env, LEAN_PATH="")
    clean.pop("LEAN_SYSROOT", None)
    prefix = lean_prefix(cwd, clean)
    driver = HERE / "scripts/CacheHash.lean"
    info = (prefix / "bin/lean").stat()
    libraries = [
        (str(p), p.stat().st_size, p.stat().st_mtime_ns) for p in (prefix / "lib/lean").glob("libLake_shared.*")
    ]
    key = hashlib.sha256(
        driver.read_bytes() + str((prefix, info.st_size, info.st_mtime_ns, libraries)).encode()
    ).hexdigest()
    target = pool / "helpers" / key
    if target.is_file():
        os.utime(target, None)
        return target
    failed = target.with_suffix(".failed.json")
    if read_json(failed).get("until", 0) > time.time():
        raise OSError("shared-cache helper unavailable for this toolchain (retried hourly)")
    with locked(pool, "helper-" + key):
        if target.is_file():
            return target
        target.parent.mkdir(parents=True, exist_ok=True)
        try:
            with (
                tempfile.TemporaryDirectory(dir=target.parent, prefix="build-") as tmp,
                contextlib.ExitStack() as leases,
            ):
                work = Path(tmp)
                leases.enter_context(locked(pool, "helperstage-" + work.name))
                shutil.copyfile(driver, work / "Main.lean")
                subprocess.run(
                    [str(prefix / "bin/lean"), "-c", "Main.c", "Main.lean"],
                    cwd=work,
                    env=clean,
                    check=True,
                    capture_output=True,
                    timeout=30,
                )
                subprocess.run(
                    [
                        str(prefix / "bin/leanc"),
                        "-O1",
                        "-o",
                        "hash",
                        "Main.c",
                        "-lLake_shared",
                        f"-Wl,-rpath,{prefix / 'lib/lean'}",
                    ],
                    cwd=work,
                    env=clean,
                    check=True,
                    capture_output=True,
                    timeout=30,
                )
                os.replace(work / "hash", target)  # Our helper binary; no build output.
        except (OSError, subprocess.SubprocessError):
            atomic_json(failed, dict(until=time.time() + 3600))
            raise
    return target


def hashes(program, paths, directory):
    request = directory / "hash-request.json"
    request.write_text(json.dumps([str(p) for p in paths]))
    timeout = max(45, len(paths) // 20)
    result = run_tool(subprocess.check_output, [str(program), str(request)], timeout=timeout, text=True)
    return {path: f"{value:016x}" for path, value in map(json.loads, result.splitlines())}


def descriptions(data):
    """Validate precisely the native module-output shape this adapter understands."""
    if not isinstance(data, dict) or not isinstance(data.get("o"), list) or not data["o"] or "i" not in data:
        raise ValueError("unsupported module outputs")
    result = []
    for key in ("o", "i", "rs", "r", "c", "b", "l"):
        values = data.get(key, [])
        for name in values if isinstance(values, list) else [values]:
            if not isinstance(name, str) or not ARTIFACT.fullmatch(name):
                raise ValueError("unsafe artifact description")
            result.append(name)
    return result


def clock():
    own = resource.getrusage(resource.RUSAGE_SELF)
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.monotonic(), own.ru_utime + own.ru_stime + children.ru_utime + children.ru_stime


def record_phase(report, name, started):
    if report is not None:
        wall, cpu = clock()
        row = report.setdefault("phases", {}).setdefault(name, dict(seconds=0, cpu_seconds=0))
        row["seconds"] = round(row["seconds"] + wall - started[0], 6)
        row["cpu_seconds"] = round(row["cpu_seconds"] + cpu - started[1], 6)


@contextlib.contextmanager
def measured(report, name):
    started = clock()
    try:
        yield
    finally:
        record_phase(report, name, started)


def mappings(download):
    # This download directory contains only fresh native CI metadata, never a
    # worker's locally compiled output mappings. Keep it in memory for this pass.
    try:
        return {
            path.stem: read_json(path)
            for path in (download / "outputs/TauCeti").glob("*.json")
            if HASH.fullmatch(path.stem)
        }
    except OSError as error:
        log(f"expanded cache metadata unavailable; retaining private fallback ({error})")
        return {}


def revision_mtime(path):
    try:
        return path.stat().st_mtime
    except FileNotFoundError:
        return 0  # Another preparation trimmed this optional revision hint.


def entries(download, manifest=None):
    for key, row in (mappings(download) if manifest is None else manifest).items():
        data = row.get("data")
        if isinstance(data, str) and ARTIFACT.fullmatch(data) and data.endswith(".ltar"):
            yield key, data


class Remembered:
    """Parsed JSON files remembered between rounds by inode, size and mtime.

    Preparation reads tens of thousands of small metadata files each round (this worker's private
    mappings, the pool's `entry.json` files), and almost all are unchanged since its last round. A
    remembered value is used only while the file's `(dev, ino, size, mtime_ns)` is exactly what it
    was when read, so a replaced file (a new inode) or one rewritten in place (a new mtime) is read
    again. A file modified within `RACY` seconds of being read is not remembered: a same-size
    rewrite inside one timestamp tick would otherwise look unchanged. Stored in the private store,
    which only this worker writes and which retention deletes as a whole, with a sha256 over its
    rows: an index that does not match it is ignored, so a damaged index is never trusted.

    `replaced_only` files (a pool `entry.json`) are only ever replaced by a rename, never rewritten,
    and hydration moves their mtime as the pool's reuse clock: for them the mtime is left out.
    """

    RACY = 2.0
    NAME = "tauceti-json-index.json"

    def __init__(self, private):
        self.path = Path(private) / self.NAME
        self.rows = {}
        self.used = {}
        self.read_count = 0
        try:
            with open(self.path) as stream:
                stored = json.load(stream)
            rows = stored.get("rows")
            if isinstance(rows, dict) and stored.get("sha256") == self._digest(rows):
                self.rows = rows
        except (OSError, ValueError, AttributeError):
            pass

    @staticmethod
    def _digest(rows):
        return hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    def read(self, path, *, replaced_only=False):
        key = str(path)
        try:
            info = os.stat(path)
        except FileNotFoundError:
            self.used.pop(key, None)
            return {}
        fingerprint = [info.st_dev, info.st_ino, info.st_size] + ([] if replaced_only else [info.st_mtime_ns])
        row = self.rows.get(key)
        if isinstance(row, list) and len(row) == 2 and row[0] == fingerprint and isinstance(row[1], dict):
            self.used[key] = row
            return row[1]
        self.read_count += 1
        value = read_json(path)
        if (replaced_only or time.time() - info.st_mtime > self.RACY) and value:
            self.used[key] = [fingerprint, value]
        else:
            self.used.pop(key, None)
        return value

    def save(self):
        """Keep what this round used: a key nothing names any more ages out."""
        if not self.read_count and self.used.keys() == self.rows.keys():
            return  # Every file was remembered: the index is already right.
        with contextlib.suppress(OSError):
            atomic_json(self.path, dict(sha256=self._digest(self.used), rows=self.used))


def private_mapping(private, key, known, remembered=None):
    if key not in known:
        path = private / "outputs/TauCeti" / (key + ".json")
        known[key] = read_json(path) if remembered is None else remembered.read(path)
    return known[key]


def hydrate(
    entry,
    private,
    input_hash,
    *,
    private_mappings=None,
    report=None,
    guard=None,
    refused=None,
    ci_outputs=None,
    remembered=None,
):
    path = entry / "entry.json"
    row = read_json(path) if remembered is None else remembered.read(path, replaced_only=True)
    names = list(dict.fromkeys(descriptions(row["data"])))
    try:
        if not all(stat.S_ISREG((entry / name).lstat().st_mode) for name in names):
            raise ValueError("incomplete expanded entry")
    except FileNotFoundError:
        raise ValueError("incomplete expanded entry") from None
    desired = dict(schemaVersion=SCHEMA, service=None, data=row["data"])
    keys = input_hash if isinstance(input_hash, list) else [input_hash]
    known = {} if private_mappings is None else private_mappings
    changed = [key for key in keys if private_mapping(private, key, known, remembered) != desired]
    from .canonical_store import Guard, fingerprint, rejected

    guard = Guard() if guard is None else guard
    refused = rejected(entry.parent.parent) if refused is None else refused
    if refused and any(fingerprint((entry / name).lstat()) in refused for name in names):
        # Relinking proved these bytes wrong: re-expand the entry from its verified archive.
        raise ValueError("entry holds bytes relinking rejected")
    # No reconcile here: hydration runs under exclusive batch locks for every round on the host,
    # and reconciling hashes whole files. The pool collector's sweep merges duplicate inodes.
    missing = [name for name in names if not (private / "artifacts" / name).is_file()]
    started = clock()
    for name in missing:
        # Deferred links stop here, before any mapping names these artifacts.
        link(entry / name, private / "artifacts" / name, guard)
    for key in changed:
        atomic_json(private / "outputs/TauCeti" / (key + ".json"), desired)
        known[key] = desired
    if ci_outputs is not None:
        ci_outputs.update(dict.fromkeys(keys, row["data"]))  # what Lake now restores for each key
    if report is not None:
        report["installed_artifacts"] = report.get("installed_artifacts", 0) + len(missing)
        report["written_mappings"] = report.get("written_mappings", 0) + len(changed)
        record_phase(report, "install", started)
    # Explicit reuse timestamp: archive mtimes and filesystem atime are not LRU.
    if time.time() - (entry / "entry.json").stat().st_mtime > 60:
        os.utime(entry / "entry.json", None)


REVISION = re.compile(r"[0-9a-f]{40}")


def foreign_inputs(download, cwd):
    """Input hashes that only revisions on another Lean toolchain list.

    The main warm-up fetches base-branch outputs under the base branch's toolchain, whose leantar
    may write a format this checkout's cannot read (0.1.20 rejects 0.1.21 archives: "unrecognized
    LGZ version"). Their input hashes cannot match this checkout's modules, so they stay private
    downloads; after a rebase, Lake restores them with the matching toolchain."""
    try:
        own = (Path(cwd) / "lean-toolchain").read_text().strip()
    except OSError:
        return set()
    paths = [p for p in (download / "revisions/TauCeti").glob("*.jsonl") if REVISION.fullmatch(p.stem)]
    if not own or not paths:
        return set()
    try:
        # One batch lookup: a revision this checkout lacks reports "missing".
        out = subprocess.run(
            ["git", "cat-file", "--batch"],
            cwd=cwd,
            input="".join(f"{p.stem}:lean-toolchain\n" for p in paths).encode(),
            capture_output=True,
            check=True,
            timeout=60,
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return set()
    foreign, native = set(), set()
    for path in paths:
        header, _, out = out.partition(b"\n")
        parts = header.split()
        toolchain = None
        if len(parts) == 3:
            size = int(parts[2])
            toolchain, out = out[:size].decode(errors="replace").strip(), out[size + 1 :]
        if toolchain is None:
            continue  # A revision this checkout lacks proves neither toolchain.
        try:
            lines = path.read_text().splitlines()[1:]
        except OSError:
            continue
        for line in lines:
            with contextlib.suppress(ValueError, TypeError, IndexError):
                (native if toolchain == own else foreign).add(json.loads(line)[0])
    return foreign - native


SEED_PER_WALK = 2  # pool maps taken from each history walk the fetch will make
SEED_RECENT = 4  # newest pool maps, for a revision CI published after this host last fetched
NAMED_ARCHIVE = re.compile(r'"([0-9a-f]{16}\.ltar)"')


def likely_revisions(pool, cwd, env, *, recent=SEED_RECENT, timeout=60, strict=False, run=subprocess.run):
    """The pool revision maps a fetch from `cwd` can pick, or None when no walk finds one.

    A walk that cannot run gives None too, or raises with `strict`. `run` stands in for
    `subprocess.run` (a caller that must stop promptly passes an interruptible one).

    The nearest `SEED_PER_WALK` published revisions walking back from HEAD and from the base
    branch, then the `recent` newest maps (a revision CI published after this host last fetched).
    """
    revisions = pool / "revisions/TauCeti"
    maps = {p.stem: p for p in revisions.glob("*.jsonl") if REVISION.fullmatch(p.stem)}
    if not maps:
        return None
    max_revs = env.get("LAKE_CACHE_MAX_REVS", "100")
    count = [] if max_revs == "0" or not max_revs.isdigit() else [f"--max-count={max_revs}"]
    chosen = []
    for ref in ("HEAD", "origin/" + os.environ.get("TAUCETI_BASE_BRANCH", "main")):
        try:
            walk = run(["git", "rev-list", *count, ref], cwd=cwd, capture_output=True, text=True, timeout=timeout)
        except (OSError, subprocess.SubprocessError):
            if strict:
                raise
            return None
        if walk.returncode != 0:
            if strict and (ref == "HEAD" or _ref_exists(cwd, ref, timeout, run)):
                # Only an absent base branch is an ordinary miss; a broken walk proves nothing.
                raise subprocess.CalledProcessError(walk.returncode, walk.args, walk.stdout, walk.stderr)
            continue
        hits = [maps[revision] for revision in walk.stdout.split() if revision in maps]
        chosen.extend(hits[:SEED_PER_WALK])
    if not chosen:
        return None
    chosen.extend(sorted(maps.values(), key=revision_mtime, reverse=True)[:recent])
    return list(dict.fromkeys(chosen))


def _ref_exists(cwd, ref, timeout, run=subprocess.run):
    """False only when Git says the ref is absent (exit 1); a ref to a missing object, or any Git
    error, counts as present, so a strict walk treats it as broken rather than as no branch."""
    found = run(["git", "rev-parse", "--verify", "--quiet", ref], cwd=cwd, capture_output=True, timeout=timeout)
    return found.returncode != 1


def revision_inputs(path):
    """The input hashes a pool revision map lists (`[input hash, archive]` rows after a header)."""
    keys = set()
    try:
        lines = path.read_text().splitlines()[1:]
    except FileNotFoundError:
        return keys  # Another preparation trimmed this revision hint.
    for line in lines:
        with contextlib.suppress(ValueError, TypeError, IndexError):
            key = json.loads(line)[0]
            if isinstance(key, str) and HASH.fullmatch(key):
                keys.add(key)
    return keys


def named_archives(pool, cwd, env):
    """The archive names this round's `lake cache get` can want, or None to seed every archive.

    Seeding hard-links each candidate into a throwaway download directory, and the directory's
    removal unlinks it again. Linking the whole pool (137,924 archives on tauchonki) cost 276,000
    metadata operations a round, serialised on XFS's per-user quota record. The fetch only reads
    archives that the revision map it picks names: the first published revision walking back from
    HEAD, then from the base branch (`warm_host_build_caches`). Pool maps for the nearest revisions
    on those walks name nearly all of them; the newest pool maps cover a revision CI published since
    this host last fetched. An archive this misses is a download Lake makes, never a wrong result.
    None (no git history, or no pool map on either walk) keeps the old seed of everything.
    """
    chosen = likely_revisions(pool, cwd, env)
    if not chosen:
        return None
    names = set()
    for path in chosen:
        try:
            names.update(NAMED_ARCHIVE.findall(path.read_text()))
        except FileNotFoundError:
            continue  # Another preparation trimmed this revision hint.
    return names


def _revision_map(path: Path) -> dict | None:
    """A CI revision map as {input hash: archive}, or None unless every entry is one `.ltar`."""
    try:
        lines = path.read_text(encoding="utf-8").splitlines()[1:]  # the first line is Lake's schema date
        rows = [json.loads(line) for line in lines if line.strip()]
    except (OSError, ValueError):
        return None
    out = {}
    for row in rows:
        if not (isinstance(row, list) and len(row) == 2 and isinstance(row[0], str) and isinstance(row[1], str)):
            return None
        if not (HASH.fullmatch(row[0]) and ARTIFACT.fullmatch(row[1]) and row[1].endswith(".ltar")):
            return None
        out[row[0]] = row[1]
    return out


def install_local_revision(download: Path, revision: str, installed: str | None) -> int | None:
    """Do what `lake cache get --rev <revision>` does when it has nothing to download, without Lake.

    Lake reads a revision map already in the cache directory instead of downloading it, overwrites
    one output description per entry, and downloads only the archives that are not there. The head
    fetch has just written the descriptions of `installed`'s map, which shares most of main's (in one
    fix round, 41,421 of main's 53,763 entries), yet Lake rewrites every one: about 17 s a round,
    against 1.6 s to write the other 12,342. When `revision`'s map and every archive it adds are
    already here, writing the entries that differ from `installed`'s leaves the directory exactly as
    Lake would.

    Returns how many descriptions were written, or None when Lake must run: no local map for either
    revision, an entry other than a single archive, an archive to download, or no description from
    the head fetch to copy Lake's service and scope fields from."""
    maps = download / "revisions/TauCeti"
    if not installed or not REVISION.fullmatch(revision):
        return None
    wanted = _revision_map(maps / f"{revision}.jsonl")
    written = _revision_map(maps / f"{installed}.jsonl")
    if wanted is None or not written:
        return None
    outputs = download / "outputs/TauCeti"
    sample = next(iter(written))
    row = read_json(outputs / f"{sample}.json")
    if not isinstance(row, dict) or row.get("data") != written[sample]:
        return None
    changed = {key: archive for key, archive in wanted.items() if written.get(key) != archive}
    if not all((download / "artifacts" / archive).is_file() for archive in set(changed.values())):
        return None
    for key, archive in changed.items():
        atomic_json(outputs / f"{key}.json", {**row, "data": archive})
    return len(changed)


def expand(*args, **options):
    """Expand and hydrate every selected archive (see `_expand`), retrying helpers that run past a deadline."""
    token = RETRY_TOOLS.set(True)
    try:
        return _expand(*args, **options)
    finally:
        RETRY_TOOLS.reset(token)


def _expand(
    download,
    private,
    cwd,
    env,
    pool,
    report,
    *,
    manifest=None,
    private_mappings=None,
    deadline=None,
    ci_outputs=None,
    remembered=None,
    selected=None,
    publish=True,
):
    """Expand and hydrate every selected archive, or raise: partial hydration is not a fallback.

    Entry locks held by another round are waited for: their holder is publishing or reading an
    entry this round needs, and a dead holder releases its lock. Only an explicit ``deadline``
    (tests) bounds the wait; the round's hard cap bounds it otherwise.

    With ``publish=False`` only archives some round already expanded are hydrated, and the
    ``(input hashes, archive)`` pairs still to expand are returned; ``selected`` takes such a list
    back. Until then those inputs keep the archive mapping `transfer` wrote, which Lake restores
    by unpacking a private copy that the round-end canonical store relinks."""
    if selected is None:
        grouped = {}
        foreign = foreign_inputs(download, cwd)
        report["foreign_toolchain"] = len(foreign)
        for input_hash, archive in entries(download, manifest):
            if input_hash not in foreign:
                grouped.setdefault(archive, []).append(input_hash)
        pending = [(inputs, archive) for archive, inputs in grouped.items()]
    else:
        pending = list(selected)
    deferred = []
    if not pending:
        return deferred
    deadline = math.inf if deadline is None else deadline
    program = None
    prefix = None
    leantar_jobs = str(max(4, min(12, os.cpu_count() or 4)))
    completed = 0
    from .canonical_store import Guard, fingerprint, reconcile, rejected

    guard = Guard()  # One lazy /proc scan for every alias this expansion may replace.
    refused = rejected(pool)  # read once per expansion, not once per entry
    for offset in range(0, len(pending), 256):
        with contextlib.ExitStack() as stack:
            missing = []
            batch = pending[offset : offset + 256]

            def hydrated(input_hash, entry):
                hydrate(
                    entry,
                    private,
                    input_hash,
                    private_mappings=private_mappings,
                    report=report,
                    guard=guard,
                    refused=refused,
                    ci_outputs=ci_outputs,
                    remembered=remembered,
                )
                report["hits"] += 1

            # Hydrating a published entry only reads it, so it takes SHARED locks: rounds that
            # hydrate the same entries never wait on each other. Exclusive locks are taken only
            # below, for the entries this batch must publish or replace.
            unusable = []
            try:
                with locked_all(pool, [archive[:-5] for _, archive in batch], deadline=deadline, shared=True):
                    for input_hash, archive in batch:
                        entry = pool / "entries" / archive[:-5]
                        try:
                            if (entry / "entry.json").is_file():
                                hydrated(input_hash, entry)
                                completed += 1
                            else:
                                missing.append((input_hash, archive, entry))
                        except (ValueError, KeyError) as error:
                            unusable.append((input_hash, archive, entry, error))
            except BlockingIOError:
                raise Unavailable("expansion entries still locked at the preparation deadline") from None
            if not missing and not unusable:
                continue
            if not publish:
                deferred += [(input_hash, archive) for input_hash, archive, *_ in missing + unusable]
                continue
            try:
                # Another publisher is useful work: wait for it, then hydrate its entry.
                keys = [archive[:-5] for _, archive, *_ in missing + unusable]
                stack.enter_context(locked_all(pool, keys, deadline=deadline))
            except BlockingIOError:
                raise Unavailable("expansion entries still locked at the preparation deadline") from None
            pending_here, missing = missing, []
            for input_hash, archive, entry, error in unusable:
                try:
                    hydrated(input_hash, entry)  # replaced by another publisher meanwhile
                    completed += 1
                    continue
                except (ValueError, KeyError, FileNotFoundError):
                    pass
                log(f"expanded cache: replacing unusable entry {archive[:-5]}: {error}")
                if entry.is_dir() and not entry.is_symlink():
                    # Only this invalid entry's alias names go, under its exclusive entry
                    # lock; every linked inode survives in its other names.
                    shutil.rmtree(entry)
                missing.append((input_hash, archive, entry))
            for input_hash, archive, entry in pending_here:
                try:
                    if (entry / "entry.json").is_file():
                        hydrated(input_hash, entry)  # another round published it meanwhile
                        completed += 1
                        continue
                except (ValueError, KeyError) as error:
                    log(f"expanded cache: replacing unusable entry {archive[:-5]}: {error}")
                    if entry.is_dir() and not entry.is_symlink():
                        shutil.rmtree(entry)
                missing.append((input_hash, archive, entry))
            if not missing:
                continue
            if program is None:
                program = native(cwd, env, pool)
            staging = pool / "staging"
            staging.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=staging, prefix="expand-") as tmp:
                work = Path(tmp)
                stack.enter_context(locked(pool, "stage-" + work.name))
                verified = hashes(program, [download / "artifacts" / a for _, a, _ in missing], work)
                jobs = []
                for input_hash, archive, _ in missing:
                    if verified[str(download / "artifacts" / archive)] != archive[:-5]:
                        raise CorruptArchive(archive)
                    base = work / archive[:-5]
                    (base / "lib").mkdir(parents=True)
                    (base / "ir").mkdir()
                    jobs.append(
                        dict(
                            file=str(download / "artifacts" / archive),
                            hash=input_hash[0],
                            base=[str(base / "lib"), str(base / "ir")],
                        )
                    )
                if prefix is None:
                    prefix = lean_prefix(cwd, env)  # once per expansion, not once per batch

                def clear_partial_output(jobs=jobs):
                    for job in jobs:
                        for directory in job["base"]:
                            shutil.rmtree(directory)
                            os.mkdir(directory)

                run_tool(
                    subprocess.run,
                    [str(prefix / "bin/leantar"), "--jobs", leantar_jobs, "-x", "-j", "-"],
                    timeout=120,
                    reset=clear_partial_output,
                    input=json.dumps(jobs),
                    text=True,
                    check=True,
                    capture_output=True,
                )
                files = [p for p in work.rglob("*") if p.is_file() and p.suffix not in (".trace", ".hash", ".json")]
                computed = hashes(program, files, work)
                for input_hash, archive, entry in missing:
                    base = work / archive[:-5]
                    traces = list(base.rglob("*.trace"))
                    if len(traces) != 1:
                        raise ValueError("archive must contain one module trace")
                    data = read_json(traces[0]).get("outputs")
                    names = descriptions(data)
                    artifacts = {
                        computed[str(p)] + "." + p.name.split(".", 1)[1]: p
                        for p in base.rglob("*")
                        if str(p) in computed
                    }
                    data["l"] = archive
                    names = descriptions(data)
                    publication = base / "publish"
                    publication.mkdir()
                    artifacts[archive] = download / "artifacts" / archive
                    for name in names:
                        # Deduplicate identical outputs across archive bundles as well as workers.
                        shared = pool / ("archives" if name.endswith(".ltar") else "artifacts") / name
                        # An identical canonical object (a local build published first) wins.
                        reconcile(pool, name, artifacts[name], guard=guard, refused=refused)
                        # Create a publication link FIRST, so a newly published canonical
                        # artifact never appears to GC as an unreferenced single link.
                        artifacts[name].chmod(0o444)  # Read-only even if `shared` keeps other bytes.
                        link(artifacts[name], publication / name, guard)
                        link(publication / name, shared, guard)
                        shared.chmod(0o444)  # Only ever removes write permission.
                        reconcile(pool, name, shared, guard=guard, refused=refused)
                        if shared.stat().st_ino != (publication / name).stat().st_ino and (
                            fingerprint(shared.lstat()) not in refused  # Never adopt rejected bytes.
                        ):
                            (publication / name).unlink()  # Our staging name.
                            link(shared, publication / name, guard)
                    atomic_json(publication / "entry.json", dict(data=data))
                    entry.parent.mkdir(parents=True, exist_ok=True)
                    os.replace(publication, entry)  # A new entry name from our staging directory.
                    hydrate(
                        entry,
                        private,
                        input_hash,
                        private_mappings=private_mappings,
                        report=report,
                        guard=guard,
                        refused=refused,
                        ci_outputs=ci_outputs,
                        remembered=remembered,
                    )
                    report["expanded"] += 1
                    completed += 1
    if completed + len(deferred) != len(pending):
        raise Unavailable(f"expanded {completed} of {len(pending)} selected archives")
    return deferred


def transfer(download, private, seeded=(), *, manifest=None, private_mappings=None, guard=None, remembered=None):
    """Preserve downloads on unsupported toolchains, without linking mutable metadata."""
    manifest = mappings(download) if manifest is None else manifest
    known = {} if private_mappings is None else private_mappings
    from .canonical_store import Guard

    guard = Guard() if guard is None else guard
    wanted = {name for _, name in entries(download, manifest)}
    for row in manifest.values():
        if isinstance(row.get("data"), dict):
            with contextlib.suppress(ValueError):
                wanted.update(descriptions(row["data"]))
    for directory in ("artifacts", "outputs", "revisions"):
        for source in (download / directory).rglob("*"):
            if directory == "artifacts" and source.name not in wanted and source.name in seeded:
                continue
            if source.is_symlink() or not source.is_file():
                continue
            target = private / directory / source.relative_to(download / directory)
            if directory == "artifacts":
                link(source, target, guard)
                continue
            if source.suffix != ".json":
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
                continue
            key = source.stem if source.parent == download / "outputs/TauCeti" else None
            before = private_mapping(private, key, known, remembered) if key in manifest else read_json(target)
            if directory == "outputs" and isinstance(before.get("data"), dict):
                try:
                    descriptions(before["data"])
                    continue  # Preserve this worker's valid expanded native mapping.
                except ValueError:
                    pass  # Repair malformed private mappings using the fresh download.
            target.parent.mkdir(parents=True, exist_ok=True)
            data = manifest[key] if key in manifest else read_json(source)
            if not data:
                continue  # Interrupted/malformed fresh metadata must not replace good private state.
            if before != data:
                atomic_json(target, data)
            if key in manifest:
                known[key] = data


class PublishedOutputs:
    """CI's outputs for each input hash a manifest names, for `drop_disagreeing_traces` without
    hydrating: an expanded pool entry's outputs (or this worker's private mapping unpacked from
    CI's archive), read when a trace asks, or only the archive name ("l") when no round has
    expanded that archive."""

    def __init__(self, pool, manifest, *, private=None):
        self.pool = pool
        self.private = private
        self.archives = dict(entries(None, manifest))

    def __bool__(self):
        return bool(self.archives)

    def get(self, input_hash):
        archive = self.archives.get(input_hash)
        if archive is None:
            return None
        with contextlib.suppress(OSError, ValueError, KeyError, TypeError):
            data = read_json(self.pool / "entries" / archive[:-5] / "entry.json")["data"]
            descriptions(data)
            return data
        if self.private is not None:
            with contextlib.suppress(OSError, ValueError, KeyError, TypeError):
                data = read_json(self.private / "outputs/TauCeti" / (input_hash + ".json"))["data"]
                if isinstance(data, dict) and data.get("l") == archive:
                    descriptions(data)
                    return data
        return {"l": archive}


def drop_disagreeing_traces(checkout, ci_outputs, report, *, guard=None):
    """Remove module traces whose input hash CI published with different outputs.

    A checkout outlives its rounds. A module an earlier round compiled keeps a trace naming its
    own input hash and its locally built outputs, and Lake trusts that trace over the CI outputs
    hydration has just mapped for the same hash. Local bytes need not equal CI's (a compiler option
    can change them), and every downstream input hash then diverges from CI's, so one stale trace
    turns into a local rebuild of everything above it. Without the trace, Lake restores CI's
    outputs by hard link from the private mapping `hydrate` wrote.

    Traces CI has not published are the agent's own work and stay. The output files stay too:
    restoring replaces them, and the canonical store's collector releases what nothing names.
    Maintenance only: an I/O failure is logged and the next preparation retries.
    """
    lib = Path(checkout) / ".lake/build/lib/lean"
    if not ci_outputs or not lib.is_dir():
        return
    from .canonical_store import LIBRARY, Guard

    guard = Guard() if guard is None else guard
    ir = lib.parent.parent / "ir"
    found = removed = skipped = 0
    try:
        for base, dirs, files in os.walk(lib, followlinks=False):
            dirs[:] = [d for d in dirs if not os.path.islink(os.path.join(base, d))]
            for file in files:
                if not file.endswith(".trace") or file.endswith(".ir.trace"):
                    continue
                trace = Path(base) / file
                try:
                    before = trace.lstat()
                except FileNotFoundError:
                    continue
                row = read_json(trace)
                ci = ci_outputs.get(row.get("depHash"))
                local = row.get("outputs")
                if not isinstance(ci, dict) or not isinstance(local, dict):
                    continue
                # "l" names the archive a restored module came from; a local build has none.
                if local.get("l") is not None and local.get("l") == ci.get("l"):
                    continue  # restored from CI's own archive
                ci_without_l = {k: v for k, v in ci.items() if k != "l"}
                if not ci_without_l:
                    # Only the CI archive name is known (on-demand mode, unexpanded archive).
                    # Traces unpacked directly from a CI `.ltar` by `leantar -x` have no "l" key
                    # and no "inputs"/"log"/"synthetic" fields (stripped by `leantar -s`), whereas
                    # local `buildAction` traces always carry "inputs", "log", and "synthetic".
                    if not any(k in row for k in ("inputs", "log", "synthetic")):
                        continue
                elif {k: v for k, v in local.items() if k != "l"} == ci_without_l:
                    continue
                found += 1
                if not guard.unlink(trace, before):
                    skipped += 1
                    continue
                removed += 1
                module, relative = file[: -len(".trace")], trace.parent.relative_to(lib)
                with contextlib.suppress(ValueError):
                    for name in descriptions(local):
                        extension = name.split(".", 1)[1]
                        output = (lib if extension in LIBRARY else ir) / relative / (module + "." + extension)
                        # Lake's per-checkout hash sidecars: never shared, rewritten on restore.
                        output.with_name(output.name + ".hash").unlink(missing_ok=True)
    except OSError as error:
        log(f"expanded cache: checking local traces against CI deferred ({error})")
    finally:
        report["ci_disagreeing_traces"] = report.get("ci_disagreeing_traces", 0) + found
        report["ci_disagreeing_removed"] = report.get("ci_disagreeing_removed", 0) + removed
        report["ci_disagreeing_skipped"] = report.get("ci_disagreeing_skipped", 0) + skipped
    if found:
        log(
            f"expanded cache: {found} local module traces disagree with CI's outputs for the same input; "
            f"removed {removed} so Lake restores CI's, deferred {skipped} busy"
        )


@contextlib.contextmanager
def preparation(cwd, env, *, refetch=None, report=None, mode="upfront"):
    """Use fresh CI metadata, reusing existing archive bytes without trusting agent mappings.

    Every failure after the operator opt-out raises `Unavailable`: a round that silently kept
    private copies would undo the one-copy-per-host invariant. `CorruptArchive` refetches once.

    ``mode`` says what happens to the archives of the revisions fetched:

    * ``upfront`` hydrates every module already expanded and expands the rest before the context
      exits, so every restore during the round is a hard link.
    * ``background`` hydrates first and expands what no round has expanded yet (most of it when
      main has moved) on a thread after the context exits, while the agent works;
      `join_background` waits for it, and a failure there is logged and leaves no fast-path receipt.
    * ``on-demand`` installs only the archive mappings. Lake unpacks the modules the round's builds
      restore (a couple of thousand of the library's fifty thousand in a fix round), and the
      round-end canonical store keeps one copy of what it unpacked. Nothing else is hydrated or
      expanded, so a revision whose input hashes moved costs its compressed archives, not the tens
      of gigabytes and minutes of expanding every module.
    """
    if mode not in MODES:
        raise ValueError(f"expanded cache mode {mode!r}: expected one of {', '.join(MODES)}")
    join_background()  # one preparation at a time per private store
    if env.get("TAUCETI_SHARED_ARTIFACTS", "1") == "0" or not env.get("LAKE_CACHE_DIR"):
        yield env
        return
    private = Path(env["LAKE_CACHE_DIR"])
    pool = root(env)
    staging = pool / "downloads"
    try:
        from .cache_storage import initialize

        initialize(pool)
        staging.mkdir(parents=True, exist_ok=True, mode=0o700)
        same_filesystem(pool, private, cwd)
        temporary = tempfile.TemporaryDirectory(dir=staging, prefix="prepare-")
    except Unavailable:
        raise
    except (OSError, ValueError) as error:
        raise Unavailable(f"expanded cache unavailable: {error}") from error
    started = time.monotonic()
    deadline = None  # wait for entry locks: see expand()
    report = {} if report is None else report
    report.update(hits=0, expanded=0)
    with contextlib.ExitStack() as owned:
        tmp = owned.enter_context(temporary)
        try:
            # A shared lease: rounds whose download names share a lock shard never exclude each
            # other, while collection (an exclusive, non-blocking attempt) still skips the tree.
            owned.enter_context(_flock(lock_path(pool, "download-" + Path(tmp).name), deadline=math.inf, shared=True))
        except OSError as error:
            raise Unavailable(f"expanded cache download lock unavailable: {error}") from error
        download = Path(tmp)
        # Pool contains only previously verified CI artifacts; private .ltars are also
        # candidates, but the native verifier checks their hash before publication.
        seeded = set()
        seed_started = clock()
        try:
            wanted = named_archives(pool, cwd, env)
            report["seed_selection"] = "all" if wanted is None else "named"
            sources = (pool / "archives", private / "artifacts")
            candidates = (
                (path for source in sources for path in source.glob("*.ltar"))
                if wanted is None
                else (source / name for name in sorted(wanted) for source in sources)
            )
            for path in candidates:
                if path.name in seeded:
                    continue
                try:
                    if ARTIFACT.fullmatch(path.name) and not path.is_symlink():
                        link(path, download / "artifacts" / path.name)
                        seeded.add(path.name)
                except FileNotFoundError:
                    continue  # Pool GC won the race, or this source lacks it; Lake can fetch it.
            # Reuse only the host-owned immutable revision maps, never agent-created metadata.
            revisions = pool / "revisions/TauCeti"
            recent = sorted(revisions.glob("*.jsonl"), key=revision_mtime, reverse=True)[:64]
            for path in recent:
                with contextlib.suppress(FileNotFoundError):
                    link(path, download / "revisions/TauCeti" / path.name)
        except Unavailable:
            raise
        except (OSError, ValueError) as error:
            raise Unavailable(f"expanded cache setup unavailable: {error}") from error
        record_phase(report, "seed", seed_started)
        report["seeded_artifacts"] = len(seeded)
        warm_env = dict(env, LAKE_CACHE_DIR=str(download))
        ready = False
        ci_outputs = {}  # input hash -> CI's output description, as hydration installs it
        try:
            with measured(report, "native_fetch"):
                yield warm_env
            ready = True
        finally:
            # Even failed expansion retains the ordinary verified downloads.
            # Copy mutable metadata, never hard-link it to something Lake may rewrite.
            with measured(report, "manifest"):
                manifest = mappings(download)
                report["mappings"] = len(manifest)
            private_mappings = {}
            remembered = Remembered(private)
            try:
                with measured(report, "transfer"):
                    transfer(
                        download,
                        private,
                        seeded,
                        manifest=manifest,
                        private_mappings=private_mappings,
                        remembered=remembered,
                    )
            except Exception as error:
                if ready:
                    raise Unavailable(f"expanded cache transfer failed: {type(error).__name__}: {error}") from error
                # The fetch's own failure is the outcome to report, not this one.
                log(f"expanded cache: transfer after a failed fetch also failed ({type(error).__name__}: {error})")
            if ready:
                with contextlib.suppress(OSError):
                    for path in (download / "revisions/TauCeti").glob("*.jsonl"):
                        if not path.is_symlink():
                            link(path, pool / "revisions/TauCeti" / path.name)
                    revisions = sorted((pool / "revisions/TauCeti").glob("*.jsonl"), key=revision_mtime, reverse=True)
                    for old in revisions[64:]:
                        old.unlink(missing_ok=True)  # Revision maps: metadata, not build outputs.
            if ready and env.get("LAKE_ARTIFACT_CACHE", "1").lower() not in ("0", "false", "off"):

                def expanded(selected, publish):
                    """`expand`, then drop checkout traces CI disagrees with; returns what is left to expand."""
                    nonlocal manifest
                    try:
                        try:
                            with measured(report, "expand_hydrate"):
                                left = expand(
                                    download,
                                    private,
                                    cwd,
                                    warm_env,
                                    pool,
                                    report,
                                    manifest=manifest,
                                    private_mappings=private_mappings,
                                    deadline=deadline,
                                    ci_outputs=ci_outputs,
                                    remembered=remembered,
                                    selected=selected,
                                    publish=publish,
                                )
                        except CorruptArchive as error:
                            # A stale local .ltar must not poison every future round. Detach
                            # the known-bad candidate and let the existing downloader repair it.
                            (download / "artifacts" / error.name).unlink(missing_ok=True)  # Our download.
                            from .canonical_store import Guard

                            alias = private / "artifacts" / error.name
                            with contextlib.suppress(FileNotFoundError):
                                if not Guard().unlink(alias, alias.lstat(), recent_ok=True):
                                    raise Unavailable(f"corrupt archive {alias} is in use; not removing it") from error
                            if refetch is None:
                                raise
                            with measured(report, "refetch"):
                                refetch(warm_env)
                            with measured(report, "manifest"):
                                manifest = mappings(download)
                                report["mappings"] = len(manifest)
                            with measured(report, "transfer"):
                                transfer(
                                    download,
                                    private,
                                    seeded,
                                    manifest=manifest,
                                    private_mappings=private_mappings,
                                    remembered=remembered,
                                )
                            with measured(report, "expand_hydrate"):
                                left = expand(
                                    download,
                                    private,
                                    cwd,
                                    warm_env,
                                    pool,
                                    report,
                                    manifest=manifest,
                                    private_mappings=private_mappings,
                                    deadline=deadline,
                                    ci_outputs=ci_outputs,
                                    remembered=remembered,
                                    publish=publish,
                                )
                        with measured(report, "ci_disagreeing"):
                            drop_disagreeing_traces(cwd, ci_outputs, report)
                        return left
                    except Unavailable:
                        raise
                    except Exception as error:
                        # Partial hydration would leave Lake unpacking private copies (case b).
                        raise Unavailable(
                            f"expanded cache preparation failed: {type(error).__name__}: {error}"
                        ) from error

                def settle():
                    remembered.save()
                    report["json_read"] = remembered.read_count
                    report["json_remembered"] = len(remembered.used)
                    finish(pool, private, report, started, env, warm_env)

                left = []
                if mode == "on-demand":
                    report["mode"] = mode
                    try:
                        with measured(report, "ci_disagreeing"):
                            drop_disagreeing_traces(cwd, PublishedOutputs(pool, manifest, private=private), report)
                    finally:
                        settle()
                else:
                    try:
                        left = expanded(None, mode == "upfront")
                    finally:
                        if not left:
                            settle()
                if left:
                    # What is left only makes Lake restores link instead of unpack, so the agent starts
                    # now. The round's `lake` wrapper reads the installed marker when the agent launches.
                    report["deferred"] = len(left)
                    env.update({key: value for key, value in warm_env.items() if key.startswith("TAUCETI_PR_CACHE_")})
                    log(
                        f"expanded cache: {report['hits']} reused in {time.monotonic() - started:.1f}s; "
                        f"expanding {len(left)} new archives while the agent works"
                    )
                    handoff = owned.pop_all()  # the download directory and its lease go with the expansion

                    def rest():
                        with handoff:
                            try:
                                expanded(left, True)
                            finally:
                                settle()

                    _start_background(rest)
            else:
                remembered.save()
                finish(pool, private, report, started, env, warm_env)


def finish(pool, private, report, started, env, warm_env):
    report["seconds"] = round(time.monotonic() - started, 3)
    report["at"] = time.time()
    status_key = hashlib.sha256(str(private).encode()).hexdigest()
    with contextlib.suppress(OSError):
        atomic_json(pool / "status" / (status_key + ".json"), report)
    env.update({key: value for key, value in warm_env.items() if key.startswith("TAUCETI_PR_CACHE_")})
    if report.get("mode") == "on-demand":
        log(
            f"expanded cache: on demand, {report.get('mappings', 0)} archive mappings installed; Lake unpacks "
            f"what the round restores; {report['seconds']:.1f}s preparation"
        )
        return
    where = " (expanded in the background)" if report.get("deferred") else ""
    log(
        f"expanded cache: {report['hits']} reused, {report['expanded']} expanded; "
        f"{report['seconds']:.1f}s preparation{where}"
    )


class Background:
    """The rest of a preparation, expanding on a thread while the round's agent works."""

    def __init__(self, work):
        self.error = None
        self.after = []  # run once the expansion completed: the fast-path receipt
        self.thread = threading.Thread(target=self._run, args=(work,), name="expanded-cache", daemon=True)

    def _run(self, work):
        try:
            work()
        except BaseException as error:  # reported by join()
            self.error = error

    def join(self):
        self.thread.join()
        if self.error is not None:
            log(
                f"expanded cache: background expansion failed ({type(self.error).__name__}: {self.error}); "
                "Lake unpacks what it needs and the next round prepares again"
            )
            return
        for callback in self.after:
            callback()


_BACKGROUND: Background | None = None


def _start_background(work):
    global _BACKGROUND
    _BACKGROUND = Background(work)
    _BACKGROUND.thread.start()


def join_background():
    """Wait for a background expansion: before any pass that relinks or reads the private store."""
    global _BACKGROUND
    running, _BACKGROUND = _BACKGROUND, None
    if running is not None:
        if running.thread.is_alive():
            log("expanded cache: waiting for the background expansion")
        running.join()


def same_filesystem(*paths):
    """Hard links need one filesystem; fail preparation instead of letting anyone copy."""
    devices = {}
    for path in paths:
        path = Path(path)
        while not path.exists() and path != path.parent:
            path = path.parent
        devices[str(path)] = path.stat().st_dev
    if len(set(devices.values())) > 1:
        raise SharedLinkUnavailable(f"build cache paths are on different filesystems: {devices}")


FASTPATH_TTL_SECONDS = 3600.0


def _fastpath_receipt(pool: Path, private: Path) -> Path:
    key = hashlib.sha256(str(private.resolve()).encode()).hexdigest()[:16]
    return pool / "status" / f"fastpath-{key}.json"


def _fastpath_fingerprint(cwd: Path, env: dict, pool: Path) -> dict | None:
    """Strict fingerprint of every input that can invalidate a worker's hydrated TauCeti cache."""
    cwd = Path(cwd)

    def git(*args: str) -> str | None:
        proc = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, timeout=15)
        return proc.stdout.strip() if proc.returncode == 0 else None

    head = git("rev-parse", "HEAD")
    base_ref = "origin/" + env.get("TAUCETI_BASE_BRANCH", os.environ.get("TAUCETI_BASE_BRANCH", "main"))
    main = git("rev-parse", "--verify", base_ref) or ""
    status = git("status", "--porcelain")
    if not head or status is None or status != "":
        return None
    rev_map = pool / "revisions/TauCeti" / f"{head}.jsonl"
    try:
        rev_st = rev_map.stat()
    except OSError:
        return None
    try:
        toolchain = (cwd / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError:
        return None
    manifest_sha = ""
    manifest_path = cwd / "lake-manifest.json"
    if manifest_path.is_file():
        manifest_sha = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
    rejected_sig = None
    rejected_path = pool / "canonical-v1" / "rejected.list"
    with contextlib.suppress(OSError):
        st = rejected_path.stat()
        rejected_sig = [st.st_mtime_ns, st.st_size]
    raw_view = env.get("TAUCETI_SHARED_MATHLIB_VIEW", "")
    if raw_view:
        view_info = read_json(cwd / ".lake/tauceti-mathlib/view.json")
        if view_info.get("key") or view_info.get("layout"):
            mathlib_view = [view_info.get("layout", ""), view_info.get("key", ""), view_info.get("rev", "")]
        else:
            mathlib_view = raw_view
    else:
        mathlib_view = ""
    return {
        "head": head,
        "main": main,
        "toolchain": toolchain,
        "manifest_sha": manifest_sha,
        "mathlib_view": mathlib_view,
        "private": str(Path(env["LAKE_CACHE_DIR"]).resolve()),
        "pool": str(pool.resolve()),
        "rev_map": [rev_st.st_mtime_ns, rev_st.st_size],
        "rejected": rejected_sig,
    }


def _fastpath_enabled(env: dict) -> bool:
    return (
        env.get("TAUCETI_LEANMR") == "1"
        and env.get("TAUCETI_CACHE_FASTPATH", "1").lower() not in ("0", "false", "no", "off")
        and env.get("TAUCETI_SHARED_ARTIFACTS", "1") != "0"
        and env.get("LAKE_ARTIFACT_CACHE", "1").lower() not in ("0", "false", "no", "off")
        and bool(env.get("LAKE_CACHE_DIR"))
    )


def try_fastpath(cwd: Path, env: dict, *, report: dict | None = None, now: float | None = None) -> bool:
    """Skip redundant full-repo fetch/hydration when this worker already prepared the exact immutable HEAD."""
    if not _fastpath_enabled(env):
        return False
    private = Path(env["LAKE_CACHE_DIR"])
    pool = root(env)
    outputs_dir = private / "outputs/TauCeti"
    if not outputs_dir.is_dir():
        return False
    try:
        if next(outputs_dir.iterdir(), None) is None:
            return False
    except OSError:
        return False
    receipt = read_json(_fastpath_receipt(pool, private))
    if not receipt or not isinstance(receipt.get("fingerprint"), dict):
        return False
    ttl = float(env.get("TAUCETI_CACHE_FASTPATH_TTL_S", FASTPATH_TTL_SECONDS))
    ts = time.time() if now is None else now
    age = ts - float(receipt.get("at", 0))
    if age < 0 or age > ttl:
        return False
    fp = _fastpath_fingerprint(cwd, env, pool)
    if fp is None or fp != receipt["fingerprint"]:
        return False
    same_filesystem(pool, private, cwd)
    pr_env = receipt.get("pr_cache_env")
    if isinstance(pr_env, dict):
        env.update({k: str(v) for k, v in pr_env.items() if k.startswith("TAUCETI_PR_CACHE_")})
    if report is not None:
        report.update(fastpath=True, hits=receipt.get("hits", 0), expanded=0, seconds=0.0)
    log(f"expanded cache: fast-path reuse for {fp['head'][:10]} (verified {age:.0f}s ago; 0.0s preparation)")
    return True


def record_fastpath(cwd: Path, env: dict, *, report: dict | None = None, now: float | None = None) -> None:
    """Persist a fast-path receipt after a clean, complete preparation for an immutable published HEAD."""
    if not _fastpath_enabled(env):
        return
    if env.get("TAUCETI_PR_CACHE_INSTALLED") != "1" or env.get("TAUCETI_PR_CACHE_MISS") == "1":
        return
    private = Path(env["LAKE_CACHE_DIR"])
    pool = root(env)
    fp = _fastpath_fingerprint(cwd, env, pool)  # now, while HEAD is the prepared commit
    if fp is None:
        return
    pr_env = {k: v for k, v in env.items() if k.startswith("TAUCETI_PR_CACHE_")}

    def write():
        payload = {
            "at": time.time() if now is None else now,
            "fingerprint": fp,
            "pr_cache_env": pr_env,
            "hits": (report or {}).get("hits", 0) + (report or {}).get("expanded", 0),
        }
        with contextlib.suppress(OSError):
            atomic_json(_fastpath_receipt(pool, private), payload)

    if _BACKGROUND is not None:
        _BACKGROUND.after.append(write)  # only a completed expansion earns a receipt
    else:
        write()


def summary():
    rows = [read_json(path) for path in (root() / "status").glob("*.json")]
    rows = [row for row in rows if time.time() - row.get("at", 0) < 3 * 86400]
    return dict(
        workers=len(rows),
        hits=sum(row.get("hits", 0) for row in rows),
        expanded=sum(row.get("expanded", 0) for row in rows),
        seconds=sum(row.get("seconds", 0) for row in rows),
    )
