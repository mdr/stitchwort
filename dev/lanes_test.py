#!/usr/bin/env python3
"""Tests for the lanes' scripts: python3 dev/lanes_test.py

Each runs copies of the scripts in a small repo of its own, with a cargo, a
task and a compiler that only write down what they were asked.
"""

import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

DEV = Path(__file__).resolve().parent
SCRIPTS = ["lanes.py", "lane-close", "build-slot", "lane-bin",
           "lane-shell", "memguard", "memguard-each", "test-one-bin", "batch-merge", "lane-suite"]

# Builds a "compiler", fails where FAIL_ON is part of its arguments, and runs
# the command in DURING first.
CARGO = """#!/bin/sh
echo "cargo slot=$BUILD_SLOT jobs=$CARGO_BUILD_JOBS $*" >> "$CALLS"
case "$*" in
  "build "*)
    mkdir -p target/release
    printf '#!/bin/sh\\necho "compiler std=$STITCHWORT_STD_DIR $*" >> "$CALLS"\\n' > target/release/stitchwort
    chmod +x target/release/stitchwort
    echo lib > target/release/libstitchwort_standalone.a ;;
esac
if [ -n "$DURING" ]; then case "$*" in *"$DURING_ON"*) sh -c "$DURING" ;; esac; fi
if [ -n "$FAIL_ON" ]; then case "$*" in *"$FAIL_ON"*) echo "it broke"; exit 101 ;; esac; fi
echo "     Summary [   0.1s] 1 test run: 1 passed"
"""
NOTE = """#!/bin/sh
echo "$(basename "$0") $*" >> "$CALLS"
"""


def write(path, text, executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    if executable:
        path.chmod(0o755)


class Repo(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.top = Path(temporary.name).resolve()
        self.repo, self.scratch, self.calls = self.top / "repo", self.top / "scratch", self.top / "calls"
        self.scratch.mkdir()
        for name in SCRIPTS:
            source, target = DEV / name, self.repo / "dev" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            (shutil.copytree if source.is_dir() else shutil.copy2)(source, target)
        for name in ("quiet", "example-run", "hash-run"):
            write(self.repo / "dev" / name, f"import os, sys\nopen(os.environ['CALLS'], 'a').write('{name} ' + ' '.join(sys.argv[1:]) + '\\n')\n")
        write(self.repo / "dev/quiet", NOTE, executable=True)
        for crate, tests in {"elab": [], "core": ["it"], "cli": ["tools", "running"], "driver": ["proofs"]}.items():
            write(self.repo / f"crates/{crate}/Cargo.toml", f'[package]\nname = "stitchwort-{crate}"\n')
            write(self.repo / f"crates/{crate}/src/lib.rs", "")
            for test in tests:
                write(self.repo / f"crates/{crate}/tests/{test}/main.rs", "")
        write(self.repo / "crates/elab/src/std/Nat.sw", "namespace Std.Nat\n")
        write(self.repo / ".gitignore", "/target\n/.claude/worktrees\n__pycache__\n")
        self.tickets({12: "Lanes"})
        write(self.top / "bin/cargo", CARGO, executable=True)
        write(self.top / "bin/task", NOTE, executable=True)
        self.env = {k: v for k, v in os.environ.items()
                    if k not in ("BUILD_SLOT", "BUILT", "CARGO_BUILD_JOBS", "LANE_SLOTS", "CARGO_BUILD_TARGET")} | {
            "PATH": f"{self.top / 'bin'}:{os.environ['PATH']}", "CALLS": str(self.calls),
            "LANE_SCRATCH_ROOT": str(self.scratch), "LANES_DIR": str(self.top / "lanes"),
            "BUILD_SLOT_POLL": "0.1", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null",
            "GIT_AUTHOR_NAME": "a", "GIT_AUTHOR_EMAIL": "a@example.com",
            "GIT_COMMITTER_NAME": "a", "GIT_COMMITTER_EMAIL": "a@example.com",
        }
        write(self.top / "lanes/slots/load", "0\n")
        self.git("init", "-q", "-b", "main")
        self.commit("start")

    def tickets(self, bodies):
        tickets = [{"id": number, "title": "t", "body": body} for number, body in bodies.items()]
        write(self.repo / "board/tickets.json", json.dumps({"tickets": tickets}))

    def git(self, *args, folder=None):
        return subprocess.run(["git", "-C", str(folder or self.repo), *args], env=self.env, check=True,
                              capture_output=True, text=True).stdout.strip()

    def commit(self, message, folder=None):
        self.git("add", "-A", folder=folder)
        self.git("commit", "-q", "--allow-empty", "-m", message, folder=folder)

    def run_dev(self, script, *args, **env):
        return subprocess.run([str(self.repo / "dev" / script), *map(str, args)], cwd=self.repo, text=True,
                              env=self.env | env, capture_output=True, timeout=120)

    def called(self):
        return self.calls.read_text() if self.calls.exists() else ""

    def assertRefused(self, done, why):
        self.assertEqual(done.returncode, 2, done.stdout + done.stderr)
        self.assertIn(why, done.stderr)


class BuildSlot(Repo):
    def start(self, *args, **env):
        return subprocess.Popen([str(self.repo / "dev/build-slot"), *args], env=self.env | env, cwd=self.repo,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def until(self, true):
        deadline = time.monotonic() + 20
        while not true():
            self.assertLess(time.monotonic(), deadline, "waited 20 s")
            time.sleep(0.05)

    def slot(self, name):
        return self.top / "lanes/slots" / name

    def stop(self, *children):
        for child in children:
            child.kill()
            child.communicate()

    def test_a_cargo_that_compiles_holds_a_slot_and_one_that_does_not_goes_through(self):
        self.run_dev("lane-bin/cargo", "build", "-p", "x")
        self.run_dev("lane-bin/cargo", "fmt")
        self.run_dev("lane-bin/cargo", "clippy")
        self.run_dev("lane-bin/cargo", "build", "nested", BUILD_SLOT="ver")
        self.run_dev("lane-bin/cargo", "nextest", "run", BUILT="1")
        self.assertEqual(self.called().splitlines(), [
            "cargo slot=1 jobs=4 build -p x", "cargo slot= jobs= fmt", "cargo slot=5 jobs=4 clippy",
            "cargo slot=ver jobs= build nested", "cargo slot= jobs=1 nextest run"])

    def test_the_exit_code_is_the_commands(self):
        self.assertEqual(self.run_dev("build-slot", "sh", "-c", "exit 7").returncode, 7)

    def test_four_builds_at_once_and_two_beside_a_batchs_check(self):
        first = [self.start("sleep", "60") for _ in range(4)]
        self.until(lambda: self.slot("4").exists())
        late = self.start("true")
        time.sleep(1)
        self.assertIsNone(late.poll())
        write(self.slot("verifier"), str(os.getpid()))
        self.stop(first[0])  # whichever slot it had, the other three are taken
        self.stop(*first[1:])
        self.assertEqual(late.wait(20), 0)
        late.communicate()
        two = [self.start("sleep", "60") for _ in range(2)]
        self.until(lambda: all(self.slot(n).read_text().strip() in {str(c.pid) for c in two} for n in "12"))
        third = self.start("true")
        time.sleep(1)
        self.assertIsNone(third.poll())
        self.stop(third, *two)

    def test_first_come_first_served(self):
        holders = [self.start("sleep", "60") for _ in range(4)]
        self.until(lambda: self.slot("4").exists())
        early = self.start("sh", "-c", "echo early >> $CALLS")
        time.sleep(1.5)  # the queue's order is by seconds
        late = self.start("sh", "-c", "echo late >> $CALLS")
        time.sleep(1)
        self.stop(*holders)
        for child in (early, late):
            self.assertEqual(child.wait(20), 0)
            child.communicate()
        self.assertEqual(self.called().split(), ["early", "late"])

    def test_no_build_begins_under_load_but_a_short_job_does(self):
        write(self.slot("load"), "31\n")
        waiting = self.start("true")
        self.assertEqual(self.run_dev("build-slot", "--short", "true").returncode, 0)
        time.sleep(0.5)
        self.assertIsNone(waiting.poll())
        write(self.slot("load"), "1\n")
        self.assertEqual(waiting.wait(20), 0)
        waiting.communicate()

    def test_a_waiter_that_is_stopped_leaves_the_queue(self):
        write(self.slot("load"), "31\n")
        waiting = self.start("true")
        self.until(lambda: self.slot("queue").is_dir() and list(self.slot("queue").iterdir()))
        waiting.send_signal(signal.SIGTERM)
        self.assertEqual(waiting.wait(20), 143)
        waiting.communicate()
        self.assertEqual(list(self.slot("queue").iterdir()), [])


class LaneClose(Repo):
    def setUp(self):
        super().setUp()
        self.lane = self.scratch / "lane-12"
        for name in ("own.sw", "sub/shared.sw", "gen/one.py", "gen/two.py", "committed.sh", "idle.sw", "log.txt",
                     "std/Nat.sw", "compiler-1/run.sh"):
            write(self.lane / name, f"-- {name}\n")
        self.tickets({12: "Try own.sw. Also Nat.sw.", 13: "See S/lane-12/sub/shared.sw and lane-12/gen/ for it;"
                      " idle.sw is another lane's."})
        self.commit("Checked with committed.sh (SW-12)")
        self.into = self.repo / "docs/reviews/SW-12-probes"

    def files(self):
        return sorted(str(p.relative_to(self.into)) for p in self.into.rglob("*") if p.is_file())

    KEPT = ["committed.sh", "gen/one.py", "gen/two.py", "own.sw.txt", "sub/shared.sw.txt"]

    def test_the_named_probes_are_copied_and_the_folder_deleted(self):
        done = self.run_dev("lane-close", "SW-12")
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertEqual(self.files(), self.KEPT)
        self.assertEqual((self.into / "own.sw.txt").read_text(), "-- own.sw\n")
        self.assertFalse(self.lane.exists())
        self.assertIn("delete idle.sw", done.stdout)
        self.assertIn("delete std/ (not searched)", done.stdout)

    def test_a_dry_run_says_the_same_and_changes_nothing(self):
        done = self.run_dev("lane-close", "--dry-run", "SW-12")
        self.assertEqual(done.returncode, 0)
        self.assertEqual(done.stdout.count("  keep "), 5)
        self.assertFalse(self.into.exists())
        self.assertTrue((self.lane / "idle.sw").exists())

    def test_a_report_keeps_what_it_names(self):
        write(self.top / "report.md", "The rest is in idle.sw.")
        self.run_dev("lane-close", "--report", self.top / "report.md", self.lane)
        self.assertEqual(self.files(), sorted([*self.KEPT, "idle.sw.txt"]))

    def test_only_a_lanes_own_folder_in_the_root(self):
        write(self.scratch / "ver-batch1/x.sw", "")
        write(self.top / "elsewhere/lane-12/x.sw", "")
        (self.scratch / "lane-15").symlink_to(self.top / "elsewhere/lane-12")
        for given, why in ((self.scratch, "isn't directly in"), (self.scratch / "ver-batch1", "isn't a lane's"),
                           (self.top / "elsewhere/lane-12", "isn't directly in"), (self.lane / "sub", "isn't directly in"),
                           (f"{self.lane}/..", "isn't directly in"), (self.scratch / "lane-15", "is a link"),
                           ("SW-15", "is a link"), ("SW-16", "there is no folder"), ("/", "isn't directly in"),
                           ("", "isn't directly in")):
            with self.subTest(str(given)):
                self.assertRefused(self.run_dev("lane-close", given), why)
        self.assertRefused(self.run_dev("lane-close", "SW-12", LANE_SCRATCH_ROOT=""), "LANE_SCRATCH_ROOT")
        self.assertTrue((self.top / "elsewhere/lane-12/x.sw").exists() and (self.lane / "own.sw").exists())

    def test_nothing_is_deleted_that_could_not_be_kept(self):
        write(self.lane / "own.sw", "x" * 300_000)
        self.assertRefused(self.run_dev("lane-close", "SW-12"), "own.sw")
        self.assertFalse(self.into.exists())
        write(self.lane / "own.sw", "short")
        write(self.into / "own.sw.txt", "another")
        self.assertRefused(self.run_dev("lane-close", "SW-12"), "differs from own.sw")
        self.assertTrue((self.lane / "own.sw").exists())

    def test_a_folder_in_use_or_that_nothing_speaks_of_stays(self):
        child = subprocess.Popen(["sleep", "60"], cwd=self.lane)
        try:
            self.assertRefused(self.run_dev("lane-close", "SW-12"), str(child.pid))
        finally:
            child.kill()
            child.wait()
        write(self.scratch / "lane-77/a.sw", "")
        self.assertRefused(self.run_dev("lane-close", "SW-77"), "no ticket SW-77")


class Others(Repo):
    def test_a_merge_says_whether_it_is_in(self):
        self.git("switch", "-q", "-c", "a")
        write(self.repo / "x", "a")
        self.commit("a")
        self.git("switch", "-q", "-c", "b", "main")
        write(self.repo / "x", "b")
        self.commit("b")
        self.git("switch", "-q", "-c", "batch", "main")
        tree = {"BATCH_TREE": str(self.repo), "MERGE_TRAILER": "By: me"}
        done = self.run_dev("batch-merge", "a", "Merge a", **tree)
        self.assertEqual((done.returncode, done.stdout[:9]), (0, "merged a:"))
        self.assertEqual(self.git("log", "-1", "--format=%B"), "Merge a\n\nBy: me")
        done = self.run_dev("batch-merge", "b", "Merge b", **tree)
        self.assertEqual(done.returncode, 1)
        self.assertIn("CONFLICT", done.stdout)
        self.assertIn("NOT merged b", done.stdout)

    def test_the_suite_refuses_another_commit_and_a_changed_folder(self):
        done = self.run_dev("lane-suite", self.repo, "0123456789", self.top / "logs")
        self.assertEqual(done.returncode, 2)
        write(self.repo / "new", "")
        done = self.run_dev("lane-suite", self.repo, "HEAD", self.top / "logs")
        self.assertIn("uncommitted", done.stdout)
        self.assertEqual(self.called(), "")

    def test_the_suite_fails_as_its_tests_do(self):
        self.assertEqual(self.run_dev("lane-suite", self.repo, "HEAD", self.top / "logs").returncode, 0)
        done = self.run_dev("lane-suite", self.repo, "HEAD", self.top / "logs", FAIL_ON="examples::")
        self.assertEqual(done.returncode, 1)

    def test_one_process_that_grows_is_stopped_and_its_neighbour_is_not(self):
        hog = "import time; b = bytearray(300 << 20); time.sleep(60)"
        parent = subprocess.Popen(["sh", "-c", f"sleep 60 & '{sys.executable}' -c '{hog}'; echo hog $?; wait"],
                                  stdout=subprocess.PIPE, text=True, start_new_session=True)
        guard = subprocess.Popen([str(self.repo / "dev/memguard-each"), str(parent.pid), "200"],
                                 stdout=subprocess.PIPE, text=True)
        try:
            self.assertEqual(parent.stdout.readline(), "hog 137\n")
            self.assertIn("memguard-each: stopped", guard.stdout.readline())
            self.assertIsNone(parent.poll())
        finally:
            os.killpg(parent.pid, signal.SIGKILL)
            parent.communicate()
            guard.communicate(timeout=20)


if __name__ == "__main__":
    unittest.main()
