#!/usr/bin/env python3
"""Tests for dev/test-dev-tools: python3 dev/test-dev-tools_test.py"""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

TOOL = Path(__file__).resolve().parent / "test-dev-tools"
PASSES = "import unittest\nclass T(unittest.TestCase):\n    def test_a(self): pass\n"
FAILS = "    def test_b(self): self.fail('it broke')\n"
MAIN = "if __name__ == '__main__': unittest.main()\n"


class T(unittest.TestCase):
    def run_on(self, files, *args):
        with tempfile.TemporaryDirectory() as folder:
            shutil.copy2(TOOL, folder)
            for name, text in files.items():
                (Path(folder) / f"{name}_test.py").write_text(text + MAIN)
            return subprocess.run([f"{folder}/test-dev-tools", *args], capture_output=True, text=True)

    def test_a_failure_is_shown_and_the_others_still_run(self):
        done = self.run_on({"bad": PASSES + FAILS, "good": PASSES})
        self.assertEqual(done.returncode, 1)
        self.assertIn("it broke", done.stdout)
        self.assertIn("dev/good_test.py", done.stdout)
        self.assertIn("failed: dev/bad_test.py", done.stderr)

    def test_a_slow_files_tests_run_one_by_one_and_not_with_quick(self):
        files = {"lanes": PASSES + FAILS, "good": PASSES}
        self.assertIn("failed: dev/lanes_test.py T.test_b", self.run_on(files).stderr)
        done = self.run_on(files, "--quick")
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("not run:  dev/lanes_test.py", done.stdout)


if __name__ == "__main__":
    unittest.main()
