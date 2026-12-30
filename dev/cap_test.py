#!/usr/bin/env python3
"""Tests for dev/cap and the Linux memory reading of dev/memguard:
python3 dev/cap_test.py"""

import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
CAP = os.path.join(HERE, "cap")

# Takes 400 MB and touches every page, prints its pid, then sleeps.
HOG = "import os, time; b = bytearray(400 << 20); print(os.getpid(), flush=True); time.sleep(60)"
# Starts a child that sleeps, prints the child's pid, and waits for it.
PARENT = (
    "import subprocess, sys; c = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)']);"
    " print(c.pid, flush=True); c.wait()"
)


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def gone(pid):
    deadline = time.monotonic() + 5
    while alive(pid) and time.monotonic() < deadline:
        time.sleep(0.05)
    return not alive(pid)


def cap(*args):
    return subprocess.run([CAP, *args], capture_output=True, text=True, timeout=60)


class Cap(unittest.TestCase):
    def test_a_command_within_both_limits_exits_as_itself(self):
        done = cap("500", "30", sys.executable, "-c", "print('hello'); raise SystemExit(3)")
        self.assertEqual(done.returncode, 3)
        self.assertEqual(done.stdout, "hello\n")
        self.assertIn("cap: exit 3, peak ", done.stderr)

    def test_past_the_memory_limit_the_command_is_killed_and_the_limit_named(self):
        done = cap("100", "30", sys.executable, "-c", HOG)
        self.assertEqual(done.returncode, 137)
        self.assertIn("over the memory limit", done.stderr)
        self.assertIn("limit 100 MB", done.stderr)
        self.assertTrue(gone(int(done.stdout.split()[0])))

    def test_past_the_time_limit_the_whole_tree_is_killed_and_the_limit_named(self):
        done = cap("500", "1", sys.executable, "-c", PARENT)
        self.assertEqual(done.returncode, 124)
        self.assertIn("over the time limit", done.stderr)
        self.assertIn("limit 1 s", done.stderr)
        self.assertTrue(gone(int(done.stdout.split()[0])))

    def test_stopping_the_cap_stops_the_command(self):
        running = subprocess.Popen(
            [CAP, "500", "30", sys.executable, "-c", PARENT],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        grandchild = int(running.stdout.readline())
        running.send_signal(signal.SIGTERM)
        _, err = running.communicate(timeout=30)
        self.assertEqual(running.returncode, 128 + signal.SIGTERM)
        self.assertIn("stopped by signal", err)
        self.assertTrue(gone(grandchild))

    def test_no_command_is_a_usage_error(self):
        done = cap("100", "10")
        self.assertNotEqual(done.returncode, 0)
        self.assertIn("usage", done.stderr)


def memguard():
    """dev/memguard as a module."""
    import importlib.machinery
    import importlib.util

    loader = importlib.machinery.SourceFileLoader("memguard", os.path.join(HERE, "memguard"))
    guard = importlib.util.module_from_spec(importlib.util.spec_from_loader("memguard", loader))
    loader.exec_module(guard)
    return guard


# A `cargo` whose `nextest run` starts three tests' worth of work: `quick`
# ends, `large` takes 300 MB until it is stopped, and `later` never starts.
CARGO = """#!/usr/bin/env python3
import json, os, signal, sys, time
if sys.argv[2] == "list":
    case = {"filter-match": {"status": "matches"}}
    tests = {"quick": case, "large": case, "later": case,
             "other": {"filter-match": {"status": "mismatch"}}}
    print(json.dumps({"rust-suites": {"pkg::it": {"testcases": tests}}}))
    sys.exit()
def stopped(*_):
    os.makedirs("target/nextest/all", exist_ok=True)
    with open("target/nextest/all/junit.xml", "w") as f:
        f.write('<testsuites><testsuite name="pkg::it"><testcase name="quick"/>'
                '<testcase name="large"><failure type="test abort" '
                'message="process aborted with signal 15 (SIGTERM)"/></testcase>'
                '</testsuite></testsuites>')
    sys.exit(1)
signal.signal(signal.SIGTERM, stopped)
held = bytearray(os.urandom(1 << 20) * 300)
time.sleep(30)
"""


class TestsNotRun(unittest.TestCase):
    def test_a_killed_run_leaves_the_tests_not_run_as_a_filter(self):
        with tempfile.TemporaryDirectory() as folder:
            cargo = os.path.join(folder, "cargo")
            with open(cargo, "w") as f:
                f.write(CARGO)
            os.chmod(cargo, 0o755)
            env = dict(os.environ, PATH=folder + os.pathsep + os.environ["PATH"])
            env.pop("STITCHWORT_MEM_CAP_GB", None)
            env.pop("CARGO_TARGET_DIR", None)
            run = ["cargo", "nextest", "run", "--profile", "all", "--test-threads", "2"]
            done = subprocess.run(
                [os.path.join(HERE, "memguard"), "--cap-gb", "0.15", "--", *run],
                cwd=folder, env=env, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(done.returncode, 137, done.stderr)
            self.assertIn("1 of 3 tests ended", done.stderr)
            self.assertIn("  pkg::it large\n", done.stderr)
            self.assertIn("1 hadn't started", done.stderr)
            with open(os.path.join(folder, "target/nextest/all/not-run.txt")) as f:
                self.assertEqual(f.read(), "(binary_id(=pkg::it) & (test(=later)))\n")

    def test_the_list_takes_the_runs_choice_of_tests_and_no_more(self):
        listed, profile = memguard().nextest_list(
            ["cargo", "nextest", "run", "--release", "-p", "a", "--no-fail-fast", "-j", "4", "--profile=all", "-E", "test(x)"]
        )
        self.assertEqual(profile, "all")
        self.assertEqual(listed[5:], ["--release", "-p", "a", "--profile=all", "-E", "test(x)"])
        self.assertIsNone(memguard().nextest_list(["cargo", "test"]))


class LinuxMemory(unittest.TestCase):
    def setUp(self):
        self.guard = memguard()

    def test_a_rollup_counts_what_is_resident_and_what_is_swapped(self):
        text = (
            "00400000-7ffd5a3f6000 ---p 00000000 00:00 0                      [rollup]\n"
            "Rss:              204800 kB\n"
            "Pss:              102400 kB\n"
            "Pss_Anon:         100000 kB\n"
            "Swap:            4194304 kB\n"
            "SwapPss:         4194304 kB\n"
            "Locked:                0 kB\n"
        )
        self.assertEqual(self.guard.rollup_bytes(text), (102400 + 4194304) * 1024)

    def test_an_empty_rollup_is_no_reading(self):
        self.assertIsNone(self.guard.rollup_bytes(""))

    def test_status_gives_the_swap(self):
        self.assertEqual(self.guard.status_swap_bytes("Name:\tx\nVmRSS:\t  10 kB\nVmSwap:\t  2048 kB\n"), 2048 * 1024)
        self.assertEqual(self.guard.status_swap_bytes("Name:\tkthreadd\n"), 0)


if __name__ == "__main__":
    unittest.main()
