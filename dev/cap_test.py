#!/usr/bin/env python3
"""Tests for dev/cap and the Linux memory reading of dev/memguard:
python3 dev/cap_test.py"""

import os
import signal
import subprocess
import sys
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


class LinuxMemory(unittest.TestCase):
    def setUp(self):
        sys.path.insert(0, HERE)
        import importlib.machinery
        import importlib.util

        loader = importlib.machinery.SourceFileLoader("memguard", os.path.join(HERE, "memguard"))
        self.guard = importlib.util.module_from_spec(importlib.util.spec_from_loader("memguard", loader))
        loader.exec_module(self.guard)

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
