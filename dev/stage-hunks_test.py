#!/usr/bin/env python3
"""Tests for dev/stage-hunks, each in a repository of its own:
python3 dev/stage-hunks_test.py"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOL = Path(__file__).resolve().with_name("stage-hunks")
OLD = "".join(f"line {n}\n" for n in range(1, 21))


class StageHunks(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repo = Path(folder.name).resolve()
        self.file = self.repo / "in/a file.txt"
        self.file.parent.mkdir()
        self.git("init", "-q")
        self.write(OLD)
        self.git("add", ".")
        self.git("-c", "user.name=T", "-c", "user.email=t@example.com", "commit", "-q", "--no-verify", "-m", "first")

    def git(self, *args):
        ran = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args], cwd=self.repo, capture_output=True)
        self.assertEqual(ran.returncode, 0, ran.stderr)
        return ran.stdout.decode()

    def write(self, text):
        self.file.write_bytes(text.encode())

    def staged(self):
        return self.git("cat-file", "blob", ":in/a file.txt")

    def tool(self, *words, ok=True, path="a file.txt"):
        ran = subprocess.run([sys.executable, str(TOOL), path, *words], cwd=self.file.parent,
                             capture_output=True, text=True)
        self.assertEqual(ran.returncode == 0, ok, ran.stdout + ran.stderr)
        return ran.stdout + ran.stderr

    def test_the_chosen_changes_are_staged_where_they_were_made(self):
        # Lines before the chosen ones come and go, so their numbers shift.
        new = OLD.replace("line 2\n", "").replace("line 5\n", "line 5\nadded\nadded\n")
        new = new.replace("line 9\n", "line nine\n").replace("line 20\n", "line 20\nlast\n")
        self.write(new)
        said = self.tool()
        self.assertIn("1: line 2, -1 +0", said)
        self.assertIn("3: line 10, -1 +1", said)
        said = self.tool("2-3")
        want = OLD.replace("line 5\n", "line 5\nadded\nadded\n").replace("line 9\n", "line nine\n")
        self.assertEqual(self.staged(), want)
        self.assertEqual(self.file.read_text(), new)
        self.assertIn("staged 2 of a file.txt; 2 left", said)
        self.tool("1", "2")
        self.assertEqual(self.staged(), new)
        self.assertIn("no unstaged changes", self.tool())

    def test_one_of_several_equal_changes(self):
        # A patch without context could land on any of them.
        self.write("same\n" * 3 + "x\n" + "same\n" * 3 + "x\n" + "same\n")
        self.git("add", ".")
        self.write("same\n" * 3 + "y\n" + "same\n" * 3 + "y\n" + "same\n")
        self.tool("2")
        self.assertEqual(self.staged(), "same\n" * 3 + "x\n" + "same\n" * 3 + "y\n" + "same\n")

    def test_a_last_line_without_an_end_and_a_carriage_return(self):
        self.write(OLD.replace("line 3\n", "line\r3\n") + "no end")
        self.tool("2")
        self.assertEqual(self.staged(), OLD + "no end")

    def test_nothing_is_staged_for_a_number_that_is_not_there(self):
        self.write("first\n" + OLD)
        for word in ("2", "0", "x", "1-2"):
            self.assertIn("Nothing was staged", self.tool(word, ok=False))
        self.assertEqual(self.staged(), OLD)

    def test_a_file_that_git_does_not_have_or_can_not_compare_by_line(self):
        (self.file.parent / "new").write_text("new\n")
        self.assertIn("isn't one file that git has", self.tool("1", ok=False, path="new"))
        self.write("a\0b")
        self.assertIn("nothing was staged", self.tool(ok=False))


if __name__ == "__main__":
    unittest.main()
