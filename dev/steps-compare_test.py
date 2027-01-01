#!/usr/bin/env python3
"""Tests for dev/steps-compare, with compilers that are scripts. Run:
python3 dev/steps-compare_test.py"""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "steps-compare"

HEADING = "declaration        elab ms   kernel ms    total ms         steps       nodes   read-back      frames"


class T(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def compiler(self, name, steps, after="", code=0):
        """A compiler whose library is cold, and its steps 50 higher, until
        its second run."""
        (self.folder / name).mkdir()
        for file, more, mark in (("cold", 50, ""), ("warm", 0, " (cached)")):
            rows = "".join(f"{d}   0.1   0.1   0.2   {s + more}   9   1   2\n" for d, s in steps)
            text = f"unit   elab ms   kernel ms   nodes   decls\ncore{mark}   5.7   3.0   36906   717\n"
            (self.folder / name / file).write_text(f"{text}\n{HEADING}\n{rows}\nlargest read-backs   nodes\n{after}")
        path = self.folder / name / "stitchwort"
        path.write_text(f'#!/bin/sh\ncd "$(dirname "$0")"\ncat cold >&2\ncp warm cold\nexit {code}\n')
        os.chmod(path, 0o755)
        return str(path)

    def compare(self, *arguments):
        command = [sys.executable, str(SCRIPT), "--out", str(self.folder / "out"), *arguments, "Some/File.sw"]
        return subprocess.run(command, capture_output=True, text=True, timeout=60)

    def test_only_what_moved_is_printed_with_the_totals_of_all(self):
        base = self.compiler("base", [("f", 100), ('test "a b"', 40), ("g, h", 7)])
        new = self.compiler("new", [("f", 110), ('test "a b"', 40), ("g, h", 7)])
        done = self.compare(base, new)
        self.assertEqual(done.returncode, 1, done.stderr)
        rows = [line.split() for line in done.stdout.splitlines()]
        self.assertEqual(rows[1], ["File:", "f", "100", "110", "+10.0%"])
        self.assertEqual(rows[2], ["total", "of", "all", "147", "157", "+6.8%"])
        self.assertEqual(done.stdout.splitlines()[3], "1 moved, 2 the same, 147 steps before and 157 after")

    def test_a_compiler_is_named_by_its_file_or_its_folder(self):
        base, new = self.compiler("base", [("f", 100)]), self.compiler("new", [("f", 110)])
        done = self.compare(os.path.dirname(base), os.path.dirname(new))
        self.assertIn("+10.0%", done.stdout, done.stderr)

    def test_the_share_that_fails_is_the_callers(self):
        base, new = self.compiler("base", [("f", 100)]), self.compiler("new", [("f", 90)])
        self.assertEqual(self.compare("--over", "10", base, new).returncode, 0)
        self.assertEqual(self.compare("--over", "9", base, new).returncode, 1)

    def test_nothing_moved_exits_0(self):
        base, new = self.compiler("base", [("f", 100)]), self.compiler("new", [("f", 100)])
        done = self.compare(base, new)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, "0 moved, 1 the same, 100 steps before and 100 after\n")

    def test_steps_taken_aside_are_shown_beside_the_change(self):
        aside = "\nsteps aside          aside      the rest\nf   25   105\n"
        base, new = self.compiler("base", [("f", 100)]), self.compiler("new", [("f", 130)], aside)
        row = self.compare(base, new).stdout.splitlines()[1]
        self.assertEqual(row.split(), ["File:", "f", "100", "130", "+30.0%", "25"])

    def test_a_change_in_steps_taken_aside_alone_is_not_one_that_moved(self):
        def aside(steps, rest):
            return f"\nsteps aside          aside      the rest\nf   {steps}   {rest}\n"

        base = self.compiler("base", [("f", 125)], aside(25, 100))
        new = self.compiler("new", [("f", 400)], aside(300, 100))
        done = self.compare(base, new)
        self.assertEqual(done.returncode, 0, done.stdout)
        lines = done.stdout.splitlines()
        self.assertEqual(lines[1].split(), ["File:", "f", "125", "400", "aside", "only", "300"])
        self.assertTrue(lines[3].startswith("0 moved, 1 aside only, 0 the same"), lines[3])
        more = self.compiler("more", [("f", 401)], aside(300, 101))
        self.assertEqual(self.compare(base, more).returncode, 1)

    def test_a_declaration_under_one_compiler_only_fails_at_any_share(self):
        base, new = self.compiler("base", [("f", 1)]), self.compiler("new", [("f", 1), ("g", 2)])
        done = self.compare("--over", "900", base, new)
        self.assertEqual(done.returncode, 1)
        self.assertEqual(done.stdout.splitlines()[1].split(), ["File:", "g", "-", "2", "new"])

    def test_a_check_with_no_table_exits_2_and_shows_what_it_said(self):
        base, new = self.compiler("base", [("f", 1)]), self.compiler("new", [], "no such file", code=2)
        done = self.compare(base, new)
        self.assertEqual(done.returncode, 2)
        self.assertIn("no such file", done.stderr)
        self.assertIn("couldn't compare Some/File.sw (nothing of it)", done.stdout.splitlines()[-1])

    def test_a_check_that_fails_after_some_declarations_is_no_pass(self):
        base, new = self.compiler("base", [("f", 1)], code=1), self.compiler("new", [("f", 1)], code=1)
        done = self.compare(base, new)
        self.assertEqual(done.returncode, 2)
        self.assertIn("couldn't compare Some/File.sw (only in part)", done.stdout.splitlines()[-1])

    def test_a_library_file_is_checked_as_one_by_each_compiler(self):
        script = (
            '#!/bin/sh\ncase "$*" in *"--std Nat/Arith.sw") ;; *) exit 1;; esac\n'
            f'echo "std/Nat/Arith.sw   5.7   3.0   36906   717"\necho "{HEADING}"\n'
            'echo "Std.f   0.1   0.1   0.2   7   9   1   2"\n'
        )
        path = self.folder / "stitchwort"
        path.write_text(script)
        os.chmod(path, 0o755)
        (self.folder / "std/core").mkdir(parents=True)
        command = [sys.executable, str(SCRIPT), str(path), str(path), str(self.folder / "std/Nat/Arith.sw")]
        done = subprocess.run(command, capture_output=True, text=True, timeout=60)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, "0 moved, 1 the same, 7 steps before and 7 after\n")


if __name__ == "__main__":
    unittest.main()
