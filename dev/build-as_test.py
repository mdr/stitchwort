#!/usr/bin/env python3
"""Tests for dev/build-as, in a small checkout with a cargo that only writes
files: python3 dev/build-as_test.py"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

DEV = Path(__file__).resolve().parent
CARGO = """#!/bin/sh
[ -z "$BROKEN" ] || exit 101
mkdir -p target/release
echo "$CODE" > target/release/stitchwort
echo runtime > target/release/libstitchwort_standalone.a
[ -z "$EDITED" ] || { sleep 0.02; touch Cargo.lock; }
"""


class BuildAs(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.top = Path(folder.name).resolve()
        self.repo = self.top / "repo"
        for name in ("build-as", "built.py", "lanes.py"):
            (self.repo / "dev").mkdir(parents=True, exist_ok=True)
            shutil.copy2(DEV / name, self.repo / "dev" / name)
        std = self.repo / "crates/elab/src/std"
        std.mkdir(parents=True)
        (std / "Nat.sw").write_text("namespace Std.Nat\n")
        (self.repo / "Cargo.lock").write_text("")
        cargo = self.top / "bin/cargo"
        cargo.parent.mkdir()
        cargo.write_text(CARGO)
        cargo.chmod(0o755)

    def build(self, name, *options, **env):
        path = f"{self.top / 'bin'}:{os.environ['PATH']}"
        env = {**os.environ, "PATH": path, "CARGO_BUILD_TARGET": "", "CODE": "one", **env}
        command = [sys.executable, str(self.repo / "dev/build-as"), *options, str(self.top / "kept" / name)]
        return subprocess.run(command, env=env, capture_output=True, text=True)

    def test_the_compiler_is_copied_with_what_it_needs(self):
        ran = self.build("a")
        self.assertEqual(ran.returncode, 0, ran.stderr)
        kept = self.top / "kept/a"
        self.assertEqual(ran.stdout, f"{kept}/stitchwort\n")
        self.assertEqual((kept / "stitchwort").read_text(), "one\n")
        self.assertEqual((kept / "libstitchwort_standalone.a").read_text(), "runtime\n")
        self.assertTrue((kept / "std/Nat.sw").is_file())

    def test_nothing_is_copied_of_a_build_that_fails_or_that_an_edit_overtook(self):
        self.build("a")
        for env, why in (({"BROKEN": "1"}, "the build failed"), ({"EDITED": "1"}, "Cargo.lock")):
            ran = self.build("b", **env)
            self.assertEqual(ran.returncode, 1)
            self.assertIn(why, ran.stderr)
            self.assertEqual([p.name for p in (self.top / "kept").iterdir()], ["a"])

    def test_a_name_is_never_written_over(self):
        self.build("a")
        ran = self.build("a", CODE="two")
        self.assertEqual(ran.returncode, 2)
        self.assertEqual((self.top / "kept/a/stitchwort").read_text(), "one\n")

    def test_the_same_compiler_under_two_names_is_told(self):
        self.build("a")
        ran = self.build("b")
        self.assertEqual(ran.returncode, 0)
        self.assertIn(f"SAME as {self.top}/kept/a/stitchwort", ran.stdout)
        self.assertEqual(self.build("c", "--old", str(self.top / "kept/a")).returncode, 4)
        ran = self.build("d", "--old", str(self.top / "kept/a"), CODE="two")
        self.assertEqual((ran.returncode, "SAME" in ran.stdout), (0, False))


if __name__ == "__main__":
    unittest.main()
