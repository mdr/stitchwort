#!/usr/bin/env python3
"""Tests of what dev/hash-run says of a name that no example has:
`python3 dev/hash-run_test.py`."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOL = Path(__file__).with_name("hash-run")
# Says of each file given after the options that it is as recorded.
COMPILER = """#!/bin/sh
shift 3
for target; do echo "$target: as recorded"; done
"""


class HashRun(unittest.TestCase):
    def run_tool(self, names, *options):
        return subprocess.run(
            [sys.executable, str(TOOL), *options, names], capture_output=True, text=True
        )

    def compiler(self, text=COMPILER):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        path = Path(folder.name) / "stitchwort"
        path.write_text(text)
        os.chmod(path, 0o755)
        return ["--compiler", str(path)]

    def test_a_name_that_matches_nothing_is_the_last_line_of_the_output(self):
        ran = self.run_tool("bare-row-stages,no-such-example", *self.compiler())
        self.assertEqual(ran.returncode, 2)
        self.assertEqual(
            ran.stdout.splitlines(),
            [
                "examples/accept/bare-row-stages.sw: as recorded",
                "hash-run: failed: no example's name contains `no-such-example`; "
                "the other 1 as they should be",
            ],
        )

    def test_it_is_told_where_no_name_matches(self):
        ran = self.run_tool("no-such-example")
        self.assertEqual(ran.returncode, 2)
        self.assertIn("no example's name contains `no-such-example`", ran.stdout)

    def test_names_that_all_match_pass(self):
        ran = self.run_tool("bare-row-stages", *self.compiler())
        self.assertEqual((ran.returncode, ran.stderr), (0, ""))
        self.assertNotIn("failed", ran.stdout)


if __name__ == "__main__":
    unittest.main()
