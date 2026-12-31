#!/usr/bin/env python3
"""Tests for dev/quiet. Run: python3 dev/quiet_test.py

Each test has its own state folder and a fake `ps`, so none sees the machine's
processes or a real window.
"""
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest

QUIET = os.path.join(os.path.dirname(os.path.abspath(__file__)), "quiet")


class T(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = folder.name
        self.env = dict(
            os.environ,
            QUIET_STATE_DIR=self.folder,
            QUIET_SECONDS="0.2",
            QUIET_GIVE_UP="1",
            QUIET_POLL="0.05",
        )
        self.env.pop("QUIET_WINDOW", None)
        self.processes("")

    def processes(self, table):
        path = os.path.join(self.folder, "ps")
        with open(path, "w") as f:
            f.write(f"#!/bin/sh\ncat <<'END'\n{table}\nEND\n")
        os.chmod(path, 0o755)
        self.env["QUIET_PS"] = path

    def start(self, *args, **env):
        child = subprocess.Popen(
            [sys.executable, QUIET, *args], env=dict(self.env, **env),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        self.addCleanup(child.communicate)
        return child

    def quiet(self, *args, **env):
        child = self.start(*args, **env)
        out, err = child.communicate(timeout=10)
        return child.returncode, out + err

    def booking(self):
        with open(os.path.join(self.folder, "window.json")) as f:
            return json.load(f)

    def age(self, seconds):
        booking = self.booking()
        booking["since"] -= seconds
        with open(os.path.join(self.folder, "window.json"), "w") as f:
            json.dump(booking, f)

    def until(self, ready):
        deadline = time.monotonic() + 5
        while not ready():
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.02)

    def is_open(self):
        try:
            return self.booking()["open"] and len(self.booking()["pids"]) == 2
        except (FileNotFoundError, ValueError):
            return False

    def test_check_passes_with_no_window(self):
        self.assertEqual(self.quiet("check"), (0, ""))

    def test_ask_books_and_refuses_another_lane(self):
        self.assertEqual(self.quiet("ask", "SW-1", "3")[0], 0)
        code, text = self.quiet("check")
        self.assertEqual(code, 75)
        self.assertIn("lane SW-1 has a window booked since", text)
        self.assertIn("3 min", text)
        code, text = self.quiet("ask", "SW-2", "3")
        self.assertEqual(code, 75)
        self.assertIn("SW-1", text)

    def test_of_many_asking_at_once_one_wins(self):
        for _ in range(3):
            asking = [self.start("ask", f"SW-{n}", "1") for n in range(8)]
            codes = [c.wait(timeout=10) for c in asking]
            self.assertEqual(sorted(codes), [0] + [75] * 7)
            os.remove(os.path.join(self.folder, "window.json"))

    def test_run_needs_the_lanes_own_booking(self):
        self.assertEqual(self.quiet("run", "SW-1", "--", "true")[0], 75)
        self.quiet("ask", "SW-1", "1")
        code, text = self.quiet("run", "SW-2", "--", "true")
        self.assertEqual(code, 75)
        self.assertIn("SW-1", text)

    def test_run_passes_the_exit_code_on_and_closes(self):
        self.quiet("ask", "SW-1", "1")
        code, _ = self.quiet("run", "SW-1", "--", "sh", "-c", 'test "$QUIET_WINDOW" = 1 && exit 7')
        self.assertEqual(code, 7)
        self.assertEqual(self.quiet("check"), (0, ""))

    def test_a_command_that_cannot_run_closes_the_window(self):
        self.quiet("ask", "SW-1", "1")
        self.assertEqual(self.quiet("run", "SW-1", "--", "/no/such/program")[0], 127)
        self.assertEqual(self.quiet("check")[0], 0)

    def test_run_gives_up_on_a_busy_machine_and_names_it(self):
        self.processes(
            "11 1 0.0 /x/bin/cargo nextest run\n"
            "12 11 0.0 /bin/sh -c child\n"
            "13 12 90.0 /usr/bin/ld out.o\n"
            "14 1 80.0 /y/target/release/deps/it-abc --exact a"
        )
        self.quiet("ask", "SW-1", "1")
        code, text = self.quiet("run", "SW-1", "--", "true")
        self.assertEqual(code, 75)
        self.assertIn("pid 13", text)
        self.assertIn("pid 14", text)
        self.assertEqual(self.quiet("check")[0], 0)

    def test_a_calm_machine_whose_ps_is_slow_is_not_given_up_on(self):
        self.processes("")
        with open(self.env["QUIET_PS"], "a") as f:
            f.write("sleep 1.1\n")
        self.quiet("ask", "SW-1", "1")
        code, text = self.quiet("run", "SW-1", "--", "true")
        self.assertEqual(code, 0, text)

    def test_editor_servers_and_other_programs_do_not_count(self):
        self.processes("11 1 99.0 /x/target/release/stitchwort lsp\n12 1 99.0 /x/bin/firefox")
        self.quiet("ask", "SW-1", "1")
        self.assertEqual(self.quiet("run", "SW-1", "--", "true")[0], 0)

    def test_a_killed_run_keeps_the_window_until_the_command_ends(self):
        done = os.path.join(self.folder, "done")
        script = f'while [ ! -e "{done}" ]; do sleep 0.05; done'
        for sig in (signal.SIGTERM, signal.SIGINT):
            self.quiet("ask", "SW-1", "1")
            running = self.start("run", "SW-1", "--", "sh", "-c", script)
            self.until(self.is_open)
            running.send_signal(sig)
            time.sleep(0.2)
            self.assertIsNone(running.poll())
            self.assertEqual(self.quiet("check")[0], 75)
            open(done, "w").close()
            self.assertEqual(running.wait(timeout=5), 128 + sig)
            self.assertEqual(self.quiet("check")[0], 0)
            os.remove(done)

    def test_a_kill_while_waiting_for_quiet_closes_the_window(self):
        self.processes("11 1 90.0 /x/bin/rustc")
        self.quiet("ask", "SW-1", "1")
        running = self.start("run", "SW-1", "--", "true", QUIET_GIVE_UP="30")
        self.assertIn("waiting", running.stderr.readline())
        running.send_signal(signal.SIGTERM)
        self.assertEqual(running.wait(timeout=5), 128 + signal.SIGTERM)
        self.assertEqual(self.quiet("check")[0], 0)

    def test_a_window_of_a_dead_process_is_closed(self):
        dead = subprocess.Popen(["true"])
        dead.wait()
        self.quiet("ask", "SW-1", "30")
        booking = self.booking()
        booking.update(pids=[dead.pid], open=True)
        with open(os.path.join(self.folder, "window.json"), "w") as f:
            json.dump(booking, f)
        self.assertEqual(self.quiet("check"), (0, ""))
        self.assertEqual(self.quiet("ask", "SW-2", "1")[0], 0)

    def test_a_booking_older_than_its_minutes_plus_five_is_closed(self):
        self.quiet("ask", "SW-1", "2")
        self.age(6 * 60)
        self.assertEqual(self.quiet("check")[0], 75)
        self.age(2 * 60)
        self.assertEqual(self.quiet("check"), (0, ""))
        self.assertFalse(os.path.exists(os.path.join(self.folder, "window.json")))

    def test_wait_returns_when_the_window_goes(self):
        self.assertEqual(self.quiet("wait")[0], 0)
        self.quiet("ask", "SW-1", "1")
        self.assertEqual(self.quiet("wait", "0.002")[0], 75)
        waiting = self.start("wait")
        time.sleep(0.2)
        self.assertIsNone(waiting.poll())
        os.remove(os.path.join(self.folder, "window.json"))
        self.assertEqual(waiting.wait(timeout=5), 0)

    def test_gate_waits_saying_so_unless_in_the_window(self):
        self.quiet("ask", "SW-1", "1")
        self.assertEqual(self.quiet("gate", QUIET_WINDOW="1"), (0, ""))
        waiting = self.start("gate")
        self.assertIn("waiting: lane SW-1", waiting.stderr.readline())
        os.remove(os.path.join(self.folder, "window.json"))
        self.assertEqual(waiting.wait(timeout=5), 0)


if __name__ == "__main__":
    unittest.main()
