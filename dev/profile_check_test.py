#!/usr/bin/env python3
"""Tests for dev/profile_check.py. Run: python3 -I dev/profile_check_test.py"""
import importlib.util
import os
import tempfile
import unittest

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("profile_check", os.path.join(here, "profile_check.py"))
profile_check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(profile_check)


class Parse(unittest.TestCase):
    def setUp(self):
        f = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
        f.write("1 + 2\n")
        f.close()
        self.stdin = f.name

    def tearDown(self):
        os.remove(self.stdin)

    def test_stdin_file_is_passed_through_with_the_command(self):
        seconds, out, stdin, command = profile_check.parse(
            ["--seconds", "2", "--out", "report.txt", "--stdin", self.stdin, "prog", "--flag"]
        )
        self.assertEqual((seconds, out, stdin), (2, "report.txt", self.stdin))
        self.assertEqual(command, ["prog", "--flag"])

    def test_without_stdin_the_default_is_none(self):
        self.assertEqual(profile_check.parse(["prog"])[2], None)

    def test_missing_stdin_file_is_a_clear_error(self):
        missing = self.stdin + ".missing"
        with self.assertRaises(SystemExit) as raised:
            profile_check.parse(["--stdin", missing, "prog"])
        self.assertIn("no such file", str(raised.exception))
        self.assertIn(missing, str(raised.exception))


if __name__ == "__main__":
    unittest.main()
