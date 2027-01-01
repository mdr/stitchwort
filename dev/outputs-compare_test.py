#!/usr/bin/env python3
"""Tests for dev/outputs-compare, with compilers that are scripts. Run:
python3 dev/outputs-compare_test.py"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "outputs-compare"


class OutputsCompare(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name).resolve()
        (self.folder / "examples").mkdir()
        for name in ("a.sw", "b.sw"):
            (self.folder / "examples" / name).write_text("")

    def compiler(self, name, script):
        """A compiler that has its arguments' last, the file, as $file."""
        path = self.folder / name / "stitchwort"
        (path.parent / "std").mkdir(parents=True)
        path.write_text(f'#!/bin/sh\nfor file; do :; done\n{script}\n')
        path.chmod(0o755)
        return str(path)

    def compare(self, *arguments):
        command = [sys.executable, str(SCRIPT), "--out", str(self.folder / "out"), *arguments,
                   str(self.folder / "examples")]
        return subprocess.run(command, capture_output=True, text=True, timeout=60)

    def test_what_differs_without_meaning_is_left_out(self):
        text = 'echo "note: checking the parts of the library: $1"; echo "in $STITCHWORT_STD_DIR: {}"; echo "$file"'
        base = self.compiler("base", text.format("0.31 s"))
        new = self.compiler("new", 'echo "note: 14 of the 20 files are ready"; ' + text.format("12 s"))
        done = self.compare(base, new)
        self.assertEqual((done.returncode, done.stdout), (0, "0 differ, 2 the same\n"), done.stderr)

    def test_an_error_told_early_is_left_out_and_the_report_is_not(self):
        early = ('echo "note: found an error at a.sw:1:2 (E-TYPE: no); still checking, the full report comes at the'
                 ' end"; echo "note: still checking \\`Main.t\\`: over 9 evaluation steps so far"; ')
        base = self.compiler("base", "echo 'error[E-TYPE]: no'")
        new = self.compiler("new", early + "echo 'error[E-TYPE]: no'")
        done = self.compare(base, new)
        self.assertEqual((done.returncode, done.stdout), (0, "0 differ, 2 the same\n"), done.stderr)
        other = self.compiler("other", early + "echo 'note: found an error in the text'")
        self.assertIn("+note: found an error in the text", self.compare(base, other).stdout)

    def test_a_compiler_is_named_by_its_file_or_its_folder(self):
        base, new = self.compiler("base", "echo one"), self.compiler("new", "echo one")
        done = self.compare(str(Path(base).parent), new)
        self.assertEqual((done.returncode, done.stdout), (0, "0 differ, 2 the same\n"), done.stderr)
        done = self.compare(str(self.folder / "examples"), new)
        self.assertIn("no compiler at", done.stderr)

    def test_a_folder_with_no_sources_is_an_error(self):
        base = self.compiler("base", "echo one")
        for source in (self.folder / "examples").glob("*.sw"):
            source.unlink()
        done = self.compare(base, base)
        self.assertEqual((done.returncode, done.stdout), (1, ""))
        self.assertIn("no .sw file in", done.stderr)

    def test_a_changed_line_and_a_changed_exit_code_are_shown_under_the_file(self):
        base = self.compiler("base", "echo one; echo two")
        new = self.compiler("new", "echo one; [ $file = a.sw ] && echo two && exit; echo three; exit 1")
        done = self.compare(base, new)
        self.assertEqual(done.returncode, 1, done.stderr)
        lines = done.stdout.splitlines()
        self.assertEqual(lines[0], f"== {self.folder}/examples/b.sw: exit 0 to 1")
        self.assertEqual(lines[2:], [" one", "-two", "+three", "1 differ, 1 the same"])

    def test_where_nothing_would_be_compared_it_fails(self):
        base = self.compiler("base", "echo one")
        (self.folder / "examples/empty").mkdir()
        (self.folder / "std/core").mkdir(parents=True)
        (self.folder / "std/Nat").mkdir()
        (self.folder / "std/Nat/Arith.sw").write_text("")
        for path, why in (("examples/empty", "no .sw file in"), ("std/Nat", "check --std Nat/Arith.sw"),
                          ("std/Nat/Arith.sw", "check --std Nat/Arith.sw")):
            done = subprocess.run([sys.executable, str(SCRIPT), base, base, str(self.folder / path)],
                                  capture_output=True, text=True, timeout=60)
            self.assertEqual((done.returncode, done.stdout), (1, ""))
            self.assertIn(why, done.stderr)

    def test_a_command_that_is_stopped_is_neither_the_same_nor_different(self):
        slow = self.compiler("slow", "[ $file = a.sw ] || exec sleep 30")
        done = self.compare("--seconds", "1", slow, slow)
        self.assertEqual(done.returncode, 2, done.stderr)
        self.assertIn("b.sw: BASE was stopped: over its time; NEW was stopped", done.stdout)
        self.assertIn("0 differ, 1 the same, 1 stopped", done.stdout)


if __name__ == "__main__":
    unittest.main()
