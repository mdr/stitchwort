#!/usr/bin/env python3
"""Tests for dev/examples-mentioning. Run: python3 dev/examples-mentioning_test.py"""
import os
import subprocess
import sys
import tempfile
import unittest

SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "examples-mentioning")


class T(unittest.TestCase):
    def run_script(self, *arguments, **exported):
        """The script's run, with a `nice` that only says so in place of the
        one it runs the tests with."""
        with tempfile.TemporaryDirectory() as folder:
            nice = os.path.join(folder, "nice")
            with open(nice, "w") as file:
                file.write("#!/bin/sh\necho ran the tests, INSTA_UPDATE=$INSTA_UPDATE\n")
            os.chmod(nice, 0o755)
            env = {**os.environ, "PATH": folder + os.pathsep + os.environ["PATH"], **exported}
            return subprocess.run(
                [sys.executable, SCRIPT, *arguments], env=env, capture_output=True, text=True
            )

    def test_no_text_prints_the_usage_and_runs_nothing(self):
        for arguments in ([], [""], [" "], ["", ""], ["--help"], ["-h"]):
            done = self.run_script(*arguments)
            self.assertEqual(done.returncode, 2, arguments)
            self.assertTrue(done.stderr.startswith("usage: "), arguments)
            self.assertEqual(done.stdout, "", arguments)

    def test_a_text_runs_the_examples_that_mention_it(self):
        done = self.run_script("[E-TYPE-MISMATCH]")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("ran the tests", done.stdout)

    def test_only_update_records(self):
        for update, said in (("", "no"), ("0", "no"), ("1", "always")):
            done = self.run_script("[E-TYPE-MISMATCH]", UPDATE=update, INSTA_UPDATE="always")
            self.assertIn(f"INSTA_UPDATE={said}\n", done.stdout, update)


if __name__ == "__main__":
    unittest.main()
