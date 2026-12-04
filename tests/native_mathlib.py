#!/usr/bin/env python3
"""leanmr/native_mathlib.py: native Mathlib for every shared build, without anyone running it by hand.

A round whose Mathlib has no native build starts one in the background and runs interpreted; a
later round loads it. Objects are content-addressed, so a new Mathlib pin recompiles only the
modules whose C changed. The libraries are linked with the toolchain whose `lean --version` is the
entry's own, and published whole or not at all. A fake `leanc` and `lean` stand in for a toolchain.
"""

import _isolated_state  # noqa: F401  (first: see tests/_isolated_state.py)

# isort: split
import fcntl
import importlib.machinery
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from leanmr import native_mathlib
from tauceti_worker import leanmr_session

ABI = "Lean (version 9.9.9, x86_64-unknown-linux-gnu, commit abc, Release)"
K1, K2, K3 = ("1" * 64, "2" * 64, "3" * 64)

FAKE_LEANC = r"""#!/usr/bin/env python3
import os, sys
from pathlib import Path
args = sys.argv[1:]
out = Path(args[args.index("-o") + 1])
with open(os.environ["FAKE_LEANC_LOG"], "a") as log:
    if "-c" in args:
        source = Path(args[-1]).read_text()
        if "BROKEN" in source:
            sys.exit("error: " + args[-1])
        out.write_text("obj(" + source + ")")
        log.write("compile " + Path(args[-1]).name + "\n")
    else:
        objects = Path(next(a for a in args if a.startswith("@"))[1:]).read_text().split()
        out.write_text("".join(Path(o).read_text() for o in objects))
        log.write("link " + out.name + " " + " ".join(a for a in args if a.startswith("-l")) + "\n")
"""


def toolchain(path: Path, version: str) -> None:
    (path / "bin").mkdir(parents=True)
    (path / "lib/lean").mkdir(parents=True)
    (path / "lib/lean/libLake_shared.so").write_text("lake")
    (path / "bin/lean").write_text(f"#!/bin/sh\necho '{version}'\n")
    (path / "bin/leanc").write_text(FAKE_LEANC)
    for tool in ("lean", "leanc"):
        (path / "bin" / tool).chmod(0o755)


class NativeMathlib(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="test-native-mathlib-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.native = self.tmp / "native"
        self.pool = self.tmp / "mathlib-builds" / "v4"
        self.leanc_log = self.tmp / "leanc.log"
        env = patch.dict(
            os.environ,
            {
                "LEANMR_NATIVE_ROOT": str(self.native),
                "TAUCETI_SHARED_MATHLIB_ROOT": str(self.tmp / "mathlib-builds"),
                "ELAN_HOME": str(self.tmp / "elan"),
                "FAKE_LEANC_LOG": str(self.leanc_log),
            },
        )
        env.start()
        self.addCleanup(env.stop)
        # The toolchain named after the entry's version is another build of it: identity, not name, decides.
        toolchain(self.tmp / "elan/toolchains/leanprover--lean4---v9.9.9", ABI.replace("abc", "other"))
        self.toolchain = self.tmp / "elan/toolchains/custom"
        toolchain(self.toolchain, ABI)

    def entry(self, key, mathlib_b="def b", abi=ABI):
        build = self.pool / "entries" / key / "build"
        files = {
            "batteries/ir/Batteries.c": "batteries root",
            "batteries/ir/Batteries/A.c": "def a",
            "mathlib/ir/Mathlib.c": "mathlib root",
            "mathlib/ir/Mathlib/B.c": mathlib_b,
            "mathlib/ir/Cache/IO.c": "Mathlib's cache tool, not part of the library",
        }
        for name, text in files.items():
            (build / name).parent.mkdir(parents=True, exist_ok=True)
            (build / name).write_text(text)
        (build.parent / "ready.json").write_text(json.dumps({"key": key, "spec": {"abi": abi}}))

    def build(self, key):
        return native_mathlib.build(key, self.pool, jobs=2, log=lambda _: None)

    def leanc_calls(self):
        calls = self.leanc_log.read_text().splitlines() if self.leanc_log.exists() else []
        self.leanc_log.unlink(missing_ok=True)
        return calls

    def test_each_package_links_against_the_ones_before_and_preload_lists_them_in_order(self):
        self.entry(K1)
        out = self.build(K1)
        self.assertEqual(native_mathlib.state(K1), "built")
        lake = self.toolchain / "lib/lean/libLake_shared.so"
        libs = [out / "lib/libbatteries_native.so", out / "lib/libmathlib_native.so"]
        self.assertEqual(native_mathlib.preload(K1), ":".join(map(str, [lake, *libs])))
        self.assertTrue(all(lib.is_file() for lib in libs))
        self.assertIn("obj(def b)", libs[1].read_text())
        calls = self.leanc_calls()
        self.assertEqual(
            sorted(c for c in calls if c.startswith("compile")),
            ["compile A.c", "compile B.c", "compile Batteries.c", "compile Mathlib.c"],
        )
        self.assertIn("link libmathlib_native.so -lbatteries_native -lLake_shared", calls)
        self.assertEqual(json.loads((out / "report.json").read_text())["toolchain"], str(self.toolchain))
        self.assertEqual(sorted(p.name for p in self.native.iterdir()), sorted([K1, f"{K1}.lock", "objects"]))

    def test_a_new_pin_compiles_only_the_modules_whose_c_changed(self):
        self.entry(K1)
        self.build(K1)
        self.leanc_calls()
        self.entry(K2, mathlib_b="def b changed")
        out = self.build(K2)
        self.assertEqual([c for c in self.leanc_calls() if c.startswith("compile")], ["compile B.c"])
        packages = json.loads((out / "report.json").read_text())["packages"]
        self.assertEqual((packages["batteries"]["reused"], packages["mathlib"]["compiled"]), (2, 1))
        self.assertIn("obj(def b changed)", (out / "lib/libmathlib_native.so").read_text())
        self.assertIn("obj(def b)", (self.native / K1 / "lib/libmathlib_native.so").read_text())

    def test_without_a_matching_toolchain_nothing_is_published_and_rounds_retry_later(self):
        self.entry(K1, abi=ABI.replace("abc", "unknown"))
        with self.assertRaisesRegex(native_mathlib.BuildError, "no toolchain"):
            self.build(K1)
        self.assertEqual(native_mathlib.state(K1), "failed")
        self.assertEqual(native_mathlib.state(K1, now=time.time() + native_mathlib.RETRY_SECONDS + 1), "missing")
        self.assertFalse((self.native / K1).exists())
        self.assertEqual(list(self.native.glob(".*.tmp")), [])

    def test_a_failed_compile_publishes_nothing_and_the_next_build_reuses_what_compiled(self):
        self.entry(K1, mathlib_b="BROKEN")
        with self.assertRaisesRegex(native_mathlib.BuildError, "B.c"):
            self.build(K1)
        self.assertIsNone(native_mathlib.preload(K1))
        self.assertEqual(list(self.native.glob(".*.tmp")), [])
        self.leanc_calls()
        self.entry(K1)
        self.build(K1)
        self.assertEqual([c for c in self.leanc_calls() if c.startswith("compile")], ["compile B.c"])
        self.assertEqual(native_mathlib.state(K1), "built")
        self.assertFalse((self.native / f"{K1}.failed").exists())

    def test_a_key_being_built_is_left_to_its_builder(self):
        self.entry(K1)
        self.native.mkdir()
        with (self.native / f"{K1}.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            (self.native / f".{K1}.123.tmp").mkdir()
            self.assertEqual(native_mathlib.state(K1), "building")
            with self.assertRaises(native_mathlib.Busy):
                self.build(K1)
            self.assertEqual(native_mathlib.collect([]), [])
        self.assertEqual(
            native_mathlib.collect([]), [str(self.native / f".{K1}.123.tmp"), str(self.native / f"{K1}.lock")]
        )

    def test_collect_follows_the_pool_and_keeps_objects_a_build_still_lists(self):
        self.entry(K1)
        self.entry(K2, mathlib_b="def b changed")
        self.build(K1)
        self.build(K2)
        objects = sorted(self.native.glob("objects/*/*.o"))
        self.assertEqual(len(objects), 5)
        later = time.time() + 2 * native_mathlib.OBJECT_MAX_AGE
        planned = native_mathlib.collect([K2], now=later, dry_run=True)
        self.assertEqual(len(sorted(self.native.glob("objects/*/*.o"))), 5)
        self.assertEqual(
            native_mathlib.collect([K2], now=time.time()), [str(self.native / K1), str(self.native / f"{K1}.lock")]
        )
        removed = native_mathlib.collect([K2], now=later)
        self.assertEqual(sorted(planned), sorted([str(self.native / K1), str(self.native / f"{K1}.lock"), *removed]))
        self.assertEqual(len(removed), 1)  # K1's own Mathlib/B.c object
        self.assertEqual(len(sorted(self.native.glob("objects/*/*.o"))), 4)
        self.assertEqual(native_mathlib.state(K2), "built")

    def test_a_round_starts_the_build_in_the_background_and_a_later_round_loads_it(self):
        self.entry(K3)
        env = dict(os.environ, TAUCETI_SHARED_MATHLIB_KEY=K3)
        lines, started = [], []
        start = native_mathlib.start_background
        with patch.object(native_mathlib, "start_background", lambda *a: started.append(start(*a)) or started[-1]):
            self.assertIsNone(leanmr_session.native(env, lines.append))
        self.assertIn("being built in the background", lines[-1])
        self.assertIn("this round runs interpreted", lines[-1])
        self.assertEqual(os.getsid(started[0].pid), started[0].pid)  # outlives the round's session
        self.assertEqual(started[0].wait(60), 0, native_mathlib.build_log(K3).read_text())
        preload = leanmr_session.native(env, lines.append)
        self.assertEqual(preload, native_mathlib.preload(K3), native_mathlib.build_log(K3).read_text())
        self.assertEqual(lines[-1], f"leanmr: native Mathlib loaded ({K3[:12]})")
        self.assertIsNone(leanmr_session.native(dict(env, LEANMR_NO_NATIVE="1"), lines.append))

    def test_a_round_after_a_failure_does_not_start_another_build(self):
        self.entry(K3, abi=ABI.replace("abc", "unknown"))
        with self.assertRaises(native_mathlib.BuildError):
            self.build(K3)
        lines = []
        with patch.object(native_mathlib, "start_background") as start:
            self.assertIsNone(leanmr_session.native(dict(os.environ, TAUCETI_SHARED_MATHLIB_KEY=K3), lines.append))
        start.assert_not_called()
        self.assertIn("failed to build", lines[-1])

    def test_switching_native_off_keeps_every_lean_interpreted_and_builds_nothing(self):
        self.entry(K1)
        self.build(K1)
        loader = importlib.machinery.SourceFileLoader(
            "tauceti_lean", str(Path(__file__).resolve().parents[1] / "scripts/tauceti-lean")
        )
        spec = importlib.util.spec_from_loader(loader.name, loader)
        tauceti_lean = importlib.util.module_from_spec(spec)
        loader.exec_module(tauceti_lean)
        env = dict(os.environ, TAUCETI_LEANMR="1", TAUCETI_SHARED_MATHLIB_KEY=K1)
        self.assertEqual(tauceti_lean.native_mathlib(env), native_mathlib.preload(K1))
        self.assertEqual(native_mathlib.main(["--disable", "segfault in PiLp.vecNotation"]), 0)
        lines = []
        with patch.object(native_mathlib, "start_background") as start:
            self.assertIsNone(leanmr_session.native(env, lines.append))
            self.assertIsNone(leanmr_session.native(dict(env, TAUCETI_SHARED_MATHLIB_KEY=K2), lines.append))
        start.assert_not_called()  # not even for a key without a build
        self.assertEqual(
            lines[0], "leanmr: native Mathlib is off (segfault in PiLp.vecNotation); this round runs interpreted"
        )
        self.assertIsNone(tauceti_lean.native_mathlib(env))
        self.assertEqual(native_mathlib.collect([K1]), [])  # the switch is not swept away
        self.assertEqual(native_mathlib.main(["--enable"]), 0)
        self.assertEqual(tauceti_lean.native_mathlib(env), native_mathlib.preload(K1))
        self.assertIsNone(tauceti_lean.native_mathlib(dict(env, LEANMR_NO_NATIVE="1")))


if __name__ == "__main__":
    unittest.main()
