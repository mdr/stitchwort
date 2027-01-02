#!/usr/bin/env python3
"""Tests of what dev/hash-run says of a name that no example has, and while it
waits: `python3 dev/hash-run_test.py`."""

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

    def test_names_of_examples_without_hashes_alone_compare_nothing(self):
        ran = self.run_tool("ability-as-type-argument", *self.compiler())
        self.assertEqual(ran.returncode, 2)
        self.assertEqual(ran.stdout.splitlines()[-1], "hash-run: failed: nothing was compared")

    def test_the_library_s_own_snapshot_is_not_taken_for_an_example(self):
        # `exists-in-prelude.sw` would match, and the prelude be left out.
        for names in ("prelude", "bare-row-stages, prelude"):
            ran = self.run_tool(names, *self.compiler())
            self.assertEqual(ran.returncode, 2)
            self.assertEqual(ran.stdout, "")
            self.assertIn("PRELUDE=1", ran.stderr)

    def test_names_that_all_match_pass(self):
        ran = self.run_tool("bare-row-stages", *self.compiler())
        self.assertEqual((ran.returncode, ran.stderr), (0, ""))
        self.assertNotIn("failed", ran.stdout)

    def test_the_compiler_s_notes_come_at_once_and_belong_to_no_example(self):
        # It ends only once the note has been read, or after a while.
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        seen = Path(folder.name) / "seen"
        waits = f'''#!/bin/sh
shift 3
echo "$1: moved"
echo "note: checking the library" >&2
for i in 1 2 3 4 5 6 7 8 9 10; do [ -e '{seen}' ] && break; sleep 1; done
[ -e '{seen}' ] && echo "  a line of it" || echo "  the note was held back"
'''
        ran = subprocess.Popen(
            [sys.executable, str(TOOL), *self.compiler(waits), "bare-row-stages"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        self.assertEqual(ran.stderr.readline(), "note: checking the library\n")
        seen.touch()
        output, _ = ran.communicate()
        self.assertEqual(output.splitlines(),
                         ["examples/accept/bare-row-stages.sw: moved", "  a line of it"])

    def test_only_what_the_compilers_differ_in_is_shown_and_recorded(self):
        # `--write` says what was asked of it; the base finds another hash for
        # one example, and both the same stale one for another.
        said = '''#!/bin/sh
how=$3; shift 3
for target; do case "$how $target" in
  --write*) echo "$target: recorded";;
  *bare-row-stages*) echo "$target: %s";;
  *cases-bool*) echo "$target: stale";;
  *) echo "$target: as recorded";;
esac; done
'''
        new = self.compiler(said % "moved")
        base = self.compiler(said % "as recorded")[1]
        (Path(base).parent / "std").mkdir()
        names = "bare-row-stages,cases-bool,cases-beside-too-large"
        ran = self.run_tool(names, *new, "--base", base, "--moved", "--update")
        example = "examples/accept/bare-row-stages.sw"
        self.assertEqual((ran.returncode, ran.stderr), (0, ""))
        self.assertEqual(ran.stdout.splitlines(), [
            f"{example}: moved",
            "  YOUR CHANGE moved it: it was as recorded before",
            f"{example}: recorded",
            "hash-run: the compilers differ in 1 of 3: bare-row-stages.sw",
        ])
        ran = self.run_tool(names, *new, "--base", base, "--moved")
        self.assertEqual(ran.returncode, 1)
        self.assertNotIn(": recorded", ran.stdout)
        self.assertEqual(self.run_tool(names, *new, "--moved").returncode, 2)

    def test_it_runs_at_the_lowest_priority_from_any(self):
        # Inside two `nice`s, macOS's 20, where `os.nice` is refused (SW-9423).
        for nice in ([], ["nice", "-n", "19"], ["nice", "-n", "15", "nice", "-n", "19"]):
            ran = subprocess.run([*nice, sys.executable, str(TOOL), *self.compiler(), "bare-row-stages"],
                                 capture_output=True, text=True)
            self.assertEqual(ran.returncode, 0, ran.stderr)


if __name__ == "__main__":
    unittest.main()
