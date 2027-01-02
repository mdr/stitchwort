#!/usr/bin/env python3
"""Tests for dev/warm-tests, in a small checkout with a compiler that is a
script: python3 dev/warm-tests_test.py"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

DEV = Path(__file__).resolve().parent


class WarmTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repo = Path(folder.name).resolve()
        (self.repo / "dev").mkdir()
        for name in ("warm-tests", "built.py", "niceness.py"):
            shutil.copy2(DEV / name, self.repo / "dev" / name)
        (self.repo / "Cargo.lock").write_text("")

    def warm(self, *options):
        env = {**os.environ, "CARGO_BUILD_TARGET": ""}
        return subprocess.run([sys.executable, str(self.repo / "dev/warm-tests"), *options],
                              env=env, capture_output=True, text=True)

    def test_it_runs_the_compiler_with_two_workers(self):
        compiler = self.repo / "target/release/stitchwort"
        compiler.parent.mkdir(parents=True)
        compiler.write_text('#!/bin/sh\necho "$STITCHWORT_TEST_THREADS workers: $*"\n')
        compiler.chmod(0o755)
        said = f"dev warm-tests --jobs 1 {self.repo}/target/tmp\n"
        self.assertEqual(self.warm().stdout, "2 workers: " + said)
        self.assertEqual(self.warm("--workers", "4").stdout, "4 workers: " + said)
        self.assertEqual(self.warm("--only", "driver").stdout,
                         "2 workers: " + said.strip() + " --only driver\n")
        # A compiler older than a source: the tests are of another build.
        os.utime(compiler, (1, 1))
        ran = self.warm()
        self.assertEqual((ran.returncode, ran.stdout), (3, ""))
        self.assertIn("older than its sources (Cargo.lock)", ran.stderr)

    def test_it_says_that_there_is_no_compiler(self):
        ran = self.warm()
        self.assertEqual(ran.returncode, 3)
        self.assertIn("no compiler at", ran.stderr)


if __name__ == "__main__":
    unittest.main()
