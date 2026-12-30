#!/usr/bin/env python3
"""Tests of dev/fmt-repo with a stand-in for the compiler:
`python3 dev/fmt-repo_test.py`."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOL = Path(__file__).with_name("fmt-repo")


class FmtRepo(unittest.TestCase):
    def run_tool(self, listed, code, *options):
        """The run, and the arguments of each run of a compiler whose
        `fmt --check` lists `listed` and exits with `code`."""
        with tempfile.TemporaryDirectory() as folder:
            log, path = Path(folder) / "log", Path(folder) / "stitchwort"
            path.write_text(f"""#!/bin/sh
echo "$@" >> '{log}'
shift
if [ "$1" != --check ]; then for f; do echo "$f"; done; exit 0; fi
echo 'error: a complaint' >&2
echo '2 files skipped as deliberately unformatted' >&2
echo 'examples/reject/a.sw' >&2
for f in {' '.join(listed)}; do echo "$f"; done
exit {code}
""")
            os.chmod(path, 0o755)
            ran = subprocess.run([sys.executable, str(TOOL), "--compiler", str(path), *options],
                                 capture_output=True, text=True)
            return ran, log.read_text().splitlines()

    def test_only_what_the_check_lists_is_formatted(self):
        ran, calls = self.run_tool(["a.sw", "b.sw"], 1)
        self.assertEqual(ran.returncode, 0)
        self.assertEqual(len(calls), 2)
        self.assertGreater(len(calls[0].split()), 300)
        self.assertEqual(calls[1], "fmt a.sw b.sw")
        self.assertEqual(ran.stdout.splitlines()[:2], ["a.sw", "b.sw"])
        # The files left alone are counted, not listed.
        self.assertEqual(ran.stderr, "error: a complaint\n"
                         "2 files skipped as deliberately unformatted\n")

    def test_a_check_changes_nothing(self):
        ran, calls = self.run_tool(["a.sw"], 1, "--check")
        self.assertEqual((ran.returncode, ran.stdout, len(calls)), (1, "a.sw\n", 1))
        self.assertEqual(self.run_tool([], 0, "--check")[0].returncode, 0)

    def test_a_file_that_can_t_be_formatted_fails_after_the_others(self):
        ran, calls = self.run_tool(["a.sw"], 2)
        self.assertEqual((ran.returncode, calls[1]), (2, "fmt a.sw"))


if __name__ == "__main__":
    unittest.main()
