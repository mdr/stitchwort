#!/usr/bin/env python3
"""Tests of dev/run-test, with a small script for the test binary:
`python3 dev/run-test_test.py`."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOL = Path(__file__).with_name("run-test")
# Lists two tests, and otherwise says which it was asked for: `b::broken`
# fails.
BINARY = """#!/bin/sh
case "$1" in --list) printf 'a::one: test\\nb::broken: test\\n'; exit 0 ;; esac
echo "asked: $*"
case "$*" in *broken*) exit 101 ;; esac
"""


class RunTest(unittest.TestCase):
    def run_tool(self, *tests):
        with tempfile.TemporaryDirectory() as folder:
            binary = Path(folder) / "library"
            binary.write_text(BINARY)
            os.chmod(binary, 0o755)
            return subprocess.run(
                [sys.executable, str(TOOL), "--binary", str(binary),
                 "--package", "stitchwort-driver", "library", *tests],
                capture_output=True, text=True,
            )

    def test_the_build_folder_says_whose_a_binary_is(self):
        with tempfile.TemporaryDirectory() as folder:
            binary = Path(folder) / "deps" / "library-0123456789abcdef"
            binary.parent.mkdir()
            binary.write_text(BINARY)
            os.chmod(binary, 0o755)

            def run():
                return subprocess.run(
                    [sys.executable, str(TOOL), "--binary", str(binary), "library", "a::one"],
                    capture_output=True, text=True,
                )

            ran = run()
            self.assertEqual(ran.returncode, 2)
            self.assertIn("--package", ran.stderr)
            owner = Path(folder) / ".fingerprint" / "stitchwort-driver-0123456789abcdef"
            owner.mkdir(parents=True)
            (owner / "test-integration-test-library").write_text("")
            self.assertIn("asked: a::one --exact", run().stdout)

    def test_the_tests_own_verdict(self):
        ran = self.run_tool("a::one")
        self.assertEqual(ran.returncode, 0)
        self.assertIn("asked: a::one --exact", ran.stdout)
        self.assertEqual(self.run_tool("a::one", "b::broken").returncode, 101)

    def test_a_name_that_matches_nothing_fails_the_run_after_the_others(self):
        ran = self.run_tool("a::one", "c::gone")
        self.assertIn("asked: a::one --exact", ran.stdout)
        self.assertEqual(ran.returncode, 2)
        self.assertTrue(ran.stderr.rstrip().endswith("contains `c::gone`"), ran.stderr)
        # A test that fails says more.
        self.assertEqual(self.run_tool("b::broken", "c::gone").returncode, 101)

    def test_nothing_runs_when_no_name_matches(self):
        ran = self.run_tool("c::gone")
        self.assertEqual((ran.returncode, ran.stdout), (2, ""))


if __name__ == "__main__":
    unittest.main()
