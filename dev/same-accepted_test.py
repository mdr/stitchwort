#!/usr/bin/env python3
"""Tests for dev/same-accepted, with a compiler that is a script. Run:
python3 dev/same-accepted_test.py"""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "same-accepted"

# `check` of a file: what `extra` does with its last line, and accepted if that
# does nothing.
COMPILER = """#!{python}
import os, sys
last = open(sys.argv[-1]).read().splitlines()[-1]
def refuse():
    print("[E-TYPE-MISMATCH] Error: type mismatch")
    sys.exit(1)
{extra}
"""


class T(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def compiler(self, extra=""):
        path = self.folder / f"stitchwort{len(list(self.folder.iterdir()))}"
        path.write_text(COMPILER.format(python=sys.executable, extra=extra))
        os.chmod(path, 0o755)
        return str(path)

    def run_on(self, *compilers):
        command = [sys.executable, str(SCRIPT), "--sample", "8", "--out", str(self.folder / "out"), *compilers]
        done = subprocess.run(command, capture_output=True, text=True, timeout=100)
        return done.returncode, done.stdout.splitlines(), done.stderr

    def test_compilers_that_agree(self):
        refuses = "if last.startswith('def d'): refuse()"
        code, lines, error = self.run_on(self.compiler(refuses), self.compiler(refuses))
        self.assertEqual(code, 0, error)
        self.assertEqual(len(lines), 1)
        self.assertIn(" 0 by one, 0 stopped", lines[0])

    def test_a_program_that_one_refuses_is_named(self):
        refuses = self.compiler("if last.startswith('test'): refuse()")
        for which, compilers in (("second", (self.compiler(), refuses)), ("first", (refuses, self.compiler()))):
            code, lines, error = self.run_on(*compilers)
            self.assertEqual(code, 1, error)
            self.assertIn(f"only the {which} refuses it: [E-TYPE-MISMATCH]", lines[0])
            self.assertIn('test "t', lines[1])

    def test_a_crash_is_neither(self):
        crash = self.compiler("if last.startswith('test'): os._exit(1)")
        code, lines, error = self.run_on(self.compiler(), crash)
        self.assertEqual(code, 1, error)
        self.assertIn("stopped or crashed (second)", lines[0])
        self.assertNotIn(" 0 stopped", lines[-1])

    def test_statements_are_counted_by_form(self):
        """A second reading is counted as the difference between the two, and
        only of what the first accepts."""
        metrics = "print('retries total: x fires=9 rescues=9 rows_known fires={} rescues={} fails=0')"
        extra = "text = open(sys.argv[-1]).read()\nif 'computing' in sys.argv[-1] and {}: refuse()"
        old = self.compiler("\n".join([metrics.format(1, 0), extra.format("'written' in sys.argv[-1]")]))
        new = self.compiler("\n".join([metrics.format(2, 1), extra.format("'definition' in sys.argv[-1]")]))
        code, lines, error = self.run_on(
            "--family", "statements", "--only", "^own / name / (alone|definition|written): computing$", old, new
        )
        self.assertEqual(code, 1, error)
        self.assertEqual(lines[0], "own / name / definition: computing: only the second refuses it: "
                                   "[E-TYPE-MISMATCH] Error: type mismatch")
        rows = {line[:46].strip(): line[46:].split() for line in lines[2:-1]}
        #                                 made both first second neither met kept
        self.assertEqual(rows["all"], ["3", "1", "1", "1", "0", "2", "2"])
        self.assertEqual(rows["written: computing"], ["1", "0", "0", "1", "0", "0", "0"])
        self.assertIn("3 programs: 1 accepted by both, 0 refused by both, 2 by one, 0 stopped", lines[-1])

    def test_every_statement_is_a_program_of_its_own(self):
        sys.path.insert(0, str(SCRIPT.parent))
        import made_up_statements

        made = list(made_up_statements.programs())
        self.assertEqual(len({name for name, _ in made}), len(made))
        for name, source in made:
            self.assertNotRegex(source, r"<\w+>|∀~|\b(ARGS|ARMS|ROW|ROWOF|ITEM|E|W|L)\b", name)


if __name__ == "__main__":
    unittest.main()
