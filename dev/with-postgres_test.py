#!/usr/bin/env python3
"""Tests of dev/with-postgres, on real servers: python3 dev/with-postgres_test.py
(about 40 s, no build; `task test:with-postgres`). --migrations needs a
compiler, so it isn't tested here."""

import contextlib
import os
import pty
import re
import signal
import subprocess
import sys
import tempfile
import time
import unittest

SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "with-postgres")
# Prints the server's process id: the first line of its own file.
SERVER = 'head -1 "$(psql -Atc "show data_directory")/postmaster.pid"'


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


class WithPostgres(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.folder = temporary.name
        # A caller's own settings, which must not reach the command.
        self.env = dict(os.environ, TMPDIR=self.folder, PGHOSTADDR="192.0.2.1", PGPASSWORD="x", SHOP_DB_PASSWORD="x")

    def start(self, *args):
        started = subprocess.Popen(
            [sys.executable, SCRIPT, *args],
            env=self.env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.addCleanup(started.communicate)
        self.addCleanup(started.terminate)
        return started

    def run_script(self, *args):
        started = self.start(*args)
        out, err = started.communicate(timeout=90)
        return started.returncode, out, err

    def assert_taken_away(self, pid):
        self.assertFalse(alive(pid), "the server is still running")
        self.assertEqual(os.listdir(self.folder), [])

    def test_the_command_gets_an_empty_database_and_its_exit_code_is_kept(self):
        code, out, err = self.run_script(
            "--prefix",
            "SHOP_DB",
            "--",
            "sh",
            "-c",
            f"{SERVER}; psql -Atc 'select count(*) from pg_stat_user_tables';"
            " psql -Atc 'show listen_addresses'; psql -Atc 'show unix_socket_directories';"
            ' [ "$PGHOST $PGPORT $PGUSER $PGDATABASE" ='
            ' "$SHOP_DB_HOST $SHOP_DB_PORT $SHOP_DB_USER $SHOP_DB_NAME" ] && echo same;'
            ' echo "${PGPASSWORD-none} ${SHOP_DB_PASSWORD-none}"; exit 7',
        )
        pid, *lines = out.splitlines()
        self.assertEqual(lines, ["0", "127.0.0.1", "", "same", "none none"], err)
        self.assertEqual((code, err), (7, ""))
        self.assert_taken_away(int(pid))

    def test_a_command_that_is_not_there_is_127(self):
        code, _, err = self.run_script("--", "no-such-command")
        self.assertEqual(code, 127)
        self.assertIn("can't run no-such-command", err)
        self.assertEqual(os.listdir(self.folder), [])

    def test_a_server_that_does_not_start_is_125_with_the_reason(self):
        code, out, err = self.run_script("--locale", "xx_YY", "--", "echo", "ran")
        self.assertEqual((code, out), (125, ""))
        self.assertIn('invalid locale name "xx_YY"', err)
        self.assertEqual(os.listdir(self.folder), [])

    def test_the_log_is_shown_on_request(self):
        _, _, err = self.run_script("--log", "--", "psql", "-qc", "select nonsense")
        self.assertIn("the server's log:", err)
        self.assertIn("STATEMENT:  select nonsense", err)

    def test_the_command_can_read_the_log(self):
        query = "psql -qc 'select nonsense' 2>/dev/null; grep -c 'STATEMENT:  select nonsense' \"$WITH_POSTGRES_LOG\""
        self.assertEqual(self.run_script("--", "sh", "-c", query), (0, "1\n", ""))

    def test_an_icu_locale_orders_texts_as_a_dictionary_does(self):
        query = "select string_agg(x, ' ' order by x) from (values ('apple'), ('Zebra')) t(x)"
        self.assertEqual(self.run_script("--", "psql", "-Atc", query)[1], "Zebra apple\n")
        self.assertEqual(self.run_script("--locale", "icu:en-US", "--", "psql", "-Atc", query)[1], "apple Zebra\n")

    def test_told_to_stop_it_stops_the_command_and_takes_the_server_away(self):
        for number in (signal.SIGTERM, signal.SIGINT):
            with self.subTest(number):
                # The sleep is the shell's child: both must go, though what a
                # shell starts with `&` ignores SIGINT.
                started = self.start("--", "sh", "-c", f"{SERVER}; sleep 60 & echo $!; sleep 0.2; wait")
                server, sleeper = (int(started.stdout.readline()) for _ in range(2))
                self.assertTrue(alive(server))
                started.send_signal(number)
                started.wait(timeout=30)
                self.assertEqual(started.returncode, 128 + number)
                self.assertFalse(alive(sleeper), "the command's child is still running")
                self.assert_taken_away(server)

    def test_ctrl_c_at_a_terminal_takes_the_server_away(self):
        # The shell itself prints the id last: one that is waiting for a program
        # which then ends well goes on after a Ctrl-C.
        command = f"server=$({SERVER}); echo $server; exec sleep 60"
        pid, terminal = pty.fork()
        if pid == 0:
            os.execve(sys.executable, [sys.executable, SCRIPT, "--", "sh", "-c", command], self.env)
        self.addCleanup(os.close, terminal)
        printed = b""
        while not (server := re.search(rb"(\d+)\r\n", printed)):
            printed += os.read(terminal, 100)
        os.write(terminal, b"\x03")
        # A process can't leave a terminal whose output nobody reads.
        with contextlib.suppress(OSError):
            while os.read(terminal, 100):
                pass
        _, status = os.waitpid(pid, 0)
        self.assertEqual(os.waitstatus_to_exitcode(status), 128 + signal.SIGINT)
        self.assert_taken_away(int(server[1]))

    def test_told_to_stop_while_the_server_starts_it_leaves_nothing(self):
        # Whichever step it is in after its folder is there.
        for wait in (0, 0.3, 0.6, 0.9, 1.2):
            with self.subTest(wait):
                started = self.start("--", "sleep", "60")
                while not os.listdir(self.folder):
                    self.assertIsNone(started.poll())
                    time.sleep(0.01)
                time.sleep(wait)
                started.terminate()
                started.wait(timeout=30)
                self.assertEqual(started.returncode, 128 + signal.SIGTERM)
                self.assertEqual(os.listdir(self.folder), [])
                # The folder's name is in the command line of a server of ours.
                running = subprocess.run(["ps", "-axo", "command"], capture_output=True, text=True).stdout
                self.assertNotIn(self.folder, running)

    def test_two_at_once_have_a_server_each(self):
        both = [
            self.start("--", "sh", "-c", f"psql -qc 'create table t{n} ()'; {SERVER}; sleep 3; psql -Atc '\\dt' | cut -d'|' -f2")
            for n in (1, 2)
        ]
        servers = [int(started.stdout.readline()) for started in both]
        self.assertNotEqual(*servers)
        self.assertTrue(all(map(alive, servers)))
        both[0].terminate()
        both[0].wait(timeout=30)
        self.assertFalse(alive(servers[0]))
        self.assertTrue(alive(servers[1]))
        out, _ = both[1].communicate(timeout=60)
        self.assertEqual((both[1].returncode, out), (0, "t2\n"))
        self.assert_taken_away(servers[1])


if __name__ == "__main__":
    unittest.main()
