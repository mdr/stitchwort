#!/usr/bin/env python3
"""Tests for dev/shrink-program: python3 dev/shrink-program_test.py"""

import importlib.machinery
import importlib.util
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

TOOL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "shrink-program")
loader = importlib.machinery.SourceFileLoader("shrink_program", TOOL)
spec = importlib.util.spec_from_loader("shrink_program", loader)
tool = importlib.util.module_from_spec(spec)
loader.exec_module(tool)

# A compiler that refuses a program with `bad` in it, and one with `(` left
# open otherwise.
FAKE = """#!/bin/sh
if grep -q bad "$2"; then echo "[E-BAD] Error: bad"; exit 1; fi
if grep -q '($' "$2"; then echo "[E-PARSE] Error: open"; exit 1; fi
"""


class ShrinkProgram(unittest.TestCase):
    def test_lines_and_brackets_go_while_it_fails(self):
        text = "one\ntwo (three (bad) four)\nfive\n"
        self.assertEqual(tool.shrink(text, lambda t: "bad" in t), "two bad\n")

    def test_codes_are_those_of_errors_alone(self):
        output = "[W-ONE] Warning: a\n[E-TWO] Error: b\n  [E-THREE] Error: quoted\n"
        self.assertEqual(tool.codes(output), {"E-TWO"})

    def test_the_program_keeps_its_one_code(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = pathlib.Path(folder)
            compiler, source, out = folder / "fake", folder / "a.sw", folder / "b.sw"
            compiler.write_text(FAKE)
            compiler.chmod(0o755)
            source.write_text("def a := (0)\n\ndef b := f (1 + bad)\n")
            command = [sys.executable, TOOL, compiler, source, out]
            done = subprocess.run(command, capture_output=True, text=True, timeout=120)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(out.read_text(), "def b := f 1 + bad\n")
            source.write_text("def a := 0\n")
            done = subprocess.run(command, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(done.returncode, 0)
            self.assertIn("not one code to keep", done.stderr)


if __name__ == "__main__":
    unittest.main()
