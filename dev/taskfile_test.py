#!/usr/bin/env python3
"""Tests of how Taskfile.yml's tasks run tests. Run: python3 dev/taskfile_test.py

A value under a task's `env:` loses to one that is already in the environment,
and a snapshot is recorded by one variable. So a run that isn't asked to record
says so on the command itself (SW-8203).
"""
import re
import subprocess
import unittest
from pathlib import Path

TASKFILE = Path(__file__).resolve().parent.parent / "Taskfile.yml"

# What decides which tests run, and whether they record.
ON_THE_COMMAND = {
    "BLESS",
    "EXAMPLES",
    "INSTA_UPDATE",
    "NAME",
    "STITCHWORT_GUIDE_CHAPTER",
    "STITCHWORT_GUIDE_EXAMPLE",
    "STITCHWORT_GUIDE_UPDATE",
    "STITCHWORT_TIER",
    "UPDATE",
}


def tasks():
    """Each task's name and its lines."""
    found, name = {}, None
    for line in TASKFILE.read_text(encoding="utf-8").split("\ntasks:\n", 1)[1].splitlines():
        head = re.match(r"  ([a-z][\w:-]*):$", line)
        if head:
            name = head.group(1)
            found[name] = []
        elif name:
            found[name].append(line)
    return found


class T(unittest.TestCase):
    def test_a_run_of_tests_says_whether_it_records(self):
        checked = 0
        for name, lines in tasks().items():
            # From the first line of the commands: a script may say it above.
            at = next((i for i, line in enumerate(lines) if line == "    cmds:"), len(lines))
            said = ""
            for line in lines[at:]:
                if line.startswith("      - "):
                    said = ""
                said += line
                runs = re.search(r"-- cargo (nextest run|test) ", line)
                if runs and "--no-run" not in line:
                    checked += 1
                    self.assertRegex(said, r"INSTA_UPDATE=|\{\{\.NO_RECORD\}\}", f"{name}: {line}")
        self.assertGreater(checked, 20)

    def test_env_blocks_hold_nothing_that_an_exported_value_may_not_change(self):
        for name, lines in tasks().items():
            inside = False
            for line in lines:
                if re.match(r"    \S", line):
                    inside = line == "    env:"
                key = re.match(r"      (\w+):", line)
                if inside and key:
                    self.assertNotIn(key.group(1), ON_THE_COMMAND, name)

    def test_snapshots_are_recorded_only_of_what_is_named(self):
        """`EXAMPLES=` in place of `NAME=` ran every hash test (SW-9423)."""
        def dry(*args):
            ran = subprocess.run(["task", "--dry", *args], cwd=TASKFILE.parent,
                                 capture_output=True, text=True)
            return ran.returncode, ran.stdout + ran.stderr
        for task in ("snap:hashes", "snap:examples"):
            for given in ([], ["EXAMPLES=a"], ["NAME="], ["ALL=0"]):
                code, said = dry(task, *given)
                self.assertNotEqual(code, 0, (task, given))
                self.assertIn("say which: NAME=", said)
                self.assertNotIn("nextest run", said)
            for given in (["NAME=a"], ["ALL=1"]):
                self.assertEqual(dry(task, *given)[0], 0, (task, given))
        for given in (["PRELUDE=1"], ["MOVED=1", "BASE=x"]):
            self.assertEqual(dry("snap:hashes", *given)[0], 0, given)


if __name__ == "__main__":
    unittest.main()
