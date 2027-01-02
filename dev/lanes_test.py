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
SCRIPTS = ["lanes.py", "niceness.py", "lane-check", "lane-ready", "lane-close", "batch-state", "build-slot", "lane-bin",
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
        with open(self.repo / "dev/hash-run", "a") as hash_run:
            hash_run.write("print('b: no hashes: only accepted and extract examples have them')\n")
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
        self.until(lambda: set(self.holders("1", "2")) == {str(c.pid) for c in two})
        third = self.start("true")
        time.sleep(1)
        self.assertIsNone(third.poll())
        self.stop(third, *two)

    def dead(self):
        """The PID of a process that has ended."""
        child = subprocess.Popen(["true"])
        child.wait()
        return child.pid

    def holders(self, *slots):
        found = []
        for name in slots:
            try:
                found.append(self.slot(name).read_text().strip())
            except FileNotFoundError:
                found.append("")
        return found

    def waiting(self):
        return list(self.slot("queue").iterdir()) if self.slot("queue").is_dir() else []

    def test_two_that_find_the_same_dead_holder_get_a_slot_each(self):
        write(self.slot("1"), f"{self.dead()}\n")
        slow = self.start("sleep", "60", BUILD_SLOT_PAUSE="3")
        self.until(self.waiting)
        time.sleep(0.5)
        # By its time it came earlier, though its file wasn't there when
        # `slow` looked at the queue.
        quick = self.start("sleep", "60", BUILD_SLOT_TIME="1")
        try:
            self.until(lambda: not self.waiting())
            self.assertEqual(set(self.holders("1", "2")), {str(slow.pid), str(quick.pid)})
        finally:
            self.stop(slow, quick)

    def test_many_that_start_at_once_over_dead_holders_never_share_a_slot(self):
        for _ in range(5):
            for n in "1234":
                write(self.slot(n), f"{self.dead()}\n")
            children = [self.start("sleep", "60", BUILD_SLOT_PAUSE="0.05") for _ in range(6)]
            try:
                started = {str(child.pid) for child in children}
                self.until(lambda: len(started & set(self.holders(*"1234"))) == 4)
                self.assertEqual(len(self.waiting()), 2)
            finally:
                self.stop(*children)

    def test_a_waiter_killed_while_it_frees_a_slot_blocks_nobody(self):
        write(self.slot("1"), f"{self.dead()}\n")
        killed = self.start("sleep", "60", BUILD_SLOT_PAUSE="60")
        self.until(self.waiting)
        time.sleep(1)
        self.assertEqual(len(self.waiting()), 1)  # it is in its pause, with the lock
        self.stop(killed)
        child = self.start("sh", "-c", "echo $BUILD_SLOT")
        self.assertEqual(child.communicate(timeout=20)[0], "1\n")
        self.assertEqual(self.waiting(), [])

    def test_a_dead_ones_pid_that_another_process_has_now_holds_nothing(self):
        other = subprocess.Popen(["sleep", "60"])
        self.addCleanup(other.wait)
        self.addCleanup(other.kill)
        yesterday = time.time() - 86400
        for name in ("1", "2", "3", "4", f"queue/{int(yesterday)}-{other.pid}"):
            write(self.slot(name), f"{other.pid}\n")
            os.utime(self.slot(name), (yesterday, yesterday))
        self.assertEqual(self.run_dev("build-slot", "true").returncode, 0)
        write(self.slot("5"), f"{other.pid}\n")  # written while it ran: a live holder's
        child = self.start("--short", "true")
        time.sleep(1.5)
        self.assertIsNone(child.poll())
        self.assertEqual(self.holders("5"), [str(other.pid)])
        self.stop(child)

    def test_first_come_first_served(self):
        holders = [self.start("sleep", "60") for _ in range(4)]
        self.until(lambda: self.slot("4").exists())
        early = self.start("sh", "-c", "echo early >> $CALLS")
        self.until(lambda: len(self.waiting()) == 1)
        late = self.start("sh", "-c", "echo late >> $CALLS")
        self.until(lambda: len(self.waiting()) == 2)
        # One slot for both, so the second begins when the first has ended.
        self.stop(holders.pop())
        for child in (early, late):
            self.assertEqual(child.wait(20), 0)
            child.communicate()
        self.stop(*holders)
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


class LaneCheck(Repo):
    def setUp(self):
        super().setUp()
        self.git("switch", "-q", "-c", "lane/SW-12")
        write(self.repo / "crates/driver/src/lib.rs", "// changed\n")
        self.commit("A change (SW-12)")
        self.lane = self.scratch / "lane-12"
        self.lane.mkdir()

    PROOF = "package(stitchwort-driver) & binary(proofs) & test(/x/)"

    def test_the_steps_are_run_in_order_in_one_slot(self):
        done = self.run_dev("lane-check", "--examples", "a,b", self.PROOF)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        steps = [line.split()[1] for line in done.stdout.splitlines() if line.startswith("ok ")]
        self.assertEqual(steps, ["format", "clippy", "compiler", "tests", "guards", "test", "examples", "hashes"])
        self.assertIn("4 tests", next(line for line in done.stdout.splitlines() if "guards" in line))
        self.assertIn("SKIPPED hashes of b: no hashes: only accepted", done.stdout)
        calls = self.called().splitlines()
        cargo = [line for line in calls if line.startswith("cargo")]
        self.assertTrue(all("slot=1 " in line for line in cargo), cargo)
        self.assertIn("clippy --release -p stitchwort-driver --all-targets -- -D warnings", cargo[1])
        self.assertIn("-p stitchwort-elab --no-run", self.called())
        self.assertIn("-p stitchwort-cli -p stitchwort-core -p stitchwort-driver"
                      " --test it --test proofs --test tools --no-run", self.called())
        self.assertEqual(sum("--no-tests=fail" in line for line in cargo), 5)
        self.assertTrue(cargo[-1].endswith(self.PROOF))
        kept = self.lane / f"compiler-{self.git('rev-parse', '--short=10', 'HEAD')}"
        self.assertTrue((kept / "stitchwort").is_file() and (kept / "std/Nat.sw").is_file())
        self.assertEqual(calls[-2:], [f"example-run --compiler {kept}/stitchwort a,b",
                                      f"hash-run --compiler {kept}/stitchwort a,b"])

    def test_it_stops_at_the_first_failure_and_names_what_was_not_run(self):
        done = self.run_dev("lane-check", "--examples", "a", self.PROOF, FAIL_ON="scan_tests")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAILED  guards", done.stdout)
        self.assertIn("it broke", done.stdout)
        self.assertIn("NOT RUN: test 1, examples, hashes", done.stdout)
        self.assertNotIn("example-run", self.called())

    def test_a_compiler_that_does_not_build_is_not_copied(self):
        done = self.run_dev("lane-check", FAIL_ON="build --release")
        self.assertEqual(done.returncode, 1)
        self.assertEqual([p.name for p in self.lane.iterdir() if p.name.startswith("compiler")], [])

    def test_each_skipped_step_is_named(self):
        self.git("switch", "-q", "-c", "lane/SW-13", "main")
        write(self.repo / "crates/elab/src/std/Nat.sw", "namespace Std.Nat\n-- changed\n")
        self.commit("A law (SW-13)")
        done = self.run_dev("lane-check", "--scratch", self.lane)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        skipped = [line.split()[1] for line in done.stdout.splitlines() if line.startswith("SKIPPED")]
        self.assertEqual(skipped, ["clippy", "named", "examples", "hashes"])

    def test_it_refuses_a_changed_file_and_warns_of_one_not_in_git(self):
        write(self.repo / "crates/driver/src/new.rs", "")
        self.assertIn("warning: crates/driver/src/new.rs isn't in git", self.run_dev("lane-check").stdout)
        write(self.repo / "crates/driver/src/lib.rs", "// again\n")
        self.calls.unlink()
        self.assertRefused(self.run_dev("lane-check"), "crates/driver/src/lib.rs")
        self.assertEqual(self.called(), "")

    def test_a_file_changed_while_it_runs_stops_it(self):
        done = self.run_dev("lane-check", DURING_ON="--no-run",
                            DURING="echo '// x' >> crates/driver/src/lib.rs")
        self.assertEqual(done.returncode, 1)
        self.assertIn("changed while it ran: crates/driver/src/lib.rs", done.stdout)
        self.assertIn("NOT RUN: guards", done.stdout)

    def test_it_refuses_a_filter_without_a_package_and_an_unknown_one(self):
        self.assertRefused(self.run_dev("lane-check", "test(x)"), "names no package")
        self.assertRefused(self.run_dev("lane-check", "package(nothing) & test(x)"), "no package `nothing`")

    def test_a_filter_without_a_binary_builds_the_library_or_the_whole_package(self):
        self.run_dev("lane-check", "package(stitchwort-driver) & kind(lib) & test(x)")
        self.assertIn("-p stitchwort-cli -p stitchwort-core -p stitchwort-driver --lib --test it --test tools --no-run",
                      self.called())
        self.run_dev("lane-check", "package(stitchwort-core) & test(x)")
        self.assertIn("-p stitchwort-core -p stitchwort-elab --no-run", self.called())
        self.assertIn("-p stitchwort-cli --test tools --no-run", self.called())


class BatchState(Repo):
    def check(self):
        logs = self.top / "logs"
        write(logs / "cli.log", "        FAIL [  12.9s] (1/2) stitchwort-cli::tools codes::a\n"
                                "        FAIL [  12.9s] (1/2) stitchwort-cli::tools codes::a\n"
                                "     TIMEOUT [ 600.2s] (2/2) stitchwort-cli::server lsp::b\n"
                                "        PASS [   0.1s] stitchwort-cli::server lsp::c\n")
        write(logs / "parts.txt", "build exit 0 07:00:01\ncli exit 100 07:00:02\nwasm exit 101 07:00:03\n")
        write(logs / "stitchwort", "")
        write(logs / "std/Nat.sw", "")
        return logs

    def test_what_failed_and_what_is_not_recorded(self):
        logs = self.check()
        write(self.repo / "crates/driver/tests/library/snapshots/a.snap.new", "")
        write(self.repo / "notes.md", "")
        done = self.run_dev("batch-state", logs)
        self.assertEqual(done.returncode, 0, done.stderr)
        facts = (self.top / "lanes/batch.tsv").read_text().splitlines()
        self.assertEqual(facts[0], f"commit\t{self.git('rev-parse', 'HEAD')}")
        self.assertEqual(facts[2:], [
            f"compiler\t{logs}/stitchwort", f"library\t{logs}/std",
            "failed\tstitchwort-cli::server lsp::b", "failed\tstitchwort-cli::tools codes::a",
            f"failed\tpart wasm ({logs}/wasm.log)",
            "stale\tcrates/driver/tests/library/snapshots/a.snap"])

    def test_what_the_check_did_not_leave_is_said(self):
        logs = self.check()
        (logs / "parts.txt").unlink()
        (logs / "stitchwort").unlink()
        out = self.run_dev("batch-state", logs).stdout
        self.assertIn("unknown\tthe compiler", out)
        self.assertIn("unknown\tparts that failed", out)


class LaneReady(BatchState):
    def setUp(self):
        super().setUp()
        self.folder = self.repo / ".claude/worktrees/SW-12"
        self.git("worktree", "add", "-q", "-b", "lane/SW-9", str(self.folder))

    # Those of BatchState run once.
    test_what_failed_and_what_is_not_recorded = None
    test_what_the_check_did_not_leave_is_said = None

    def test_a_used_folder_is_switched_built_and_described(self):
        write(self.repo / "crates/driver/tests/library/snapshots/old.snap", "new")
        write(self.repo / "crates/driver/tests/library/snapshots/still.snap", "new")
        self.run_dev("batch-state", self.check())
        self.git("add", "crates/driver/tests/library/snapshots/old.snap")
        self.git("commit", "-q", "-m", "Recorded")
        (self.repo / "crates/driver/tests/library/snapshots/still.snap").unlink()
        done = self.run_dev("lane-ready", "SW-12", "cli,driver")
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertEqual(self.git("branch", "--show-current", folder=self.folder), "lane/SW-12")
        self.assertIn("nextest run --release -p stitchwort-cli -p stitchwort-driver --no-run", self.called())
        short = self.git("rev-parse", "--short=10", "main")
        kept = self.scratch / "lane-12" / f"compiler-{short}"
        self.assertIn(f"compiler std={kept}/std check ready.sw", self.called())
        self.assertIn(f'compiler std={kept}/std search "Nat.mulOne"', self.called())
        state = (self.scratch / "lane-12/STATE.md").read_text()
        for line in (f"Base commit: `{short}`", f"Compiler: `{kept}/stitchwort`", "the same one, since",
                     "1 commits before this base", "- `stitchwort-cli::tools codes::a`",
                     "- `crates/driver/tests/library/snapshots/still.snap`"):
            self.assertIn(line, state)
        self.assertNotIn("old.snap", state)

    def test_without_a_batchs_check_it_says_so(self):
        self.assertEqual(self.run_dev("lane-ready", "SW-12").returncode, 0)
        self.assertIn("**Not known:** no batch's check", (self.scratch / "lane-12/STATE.md").read_text())

    def test_a_folder_with_uncommitted_changes_stays_on_its_branch(self):
        for name in ("crates/core/src/lib.rs", "untracked.txt"):
            with self.subTest(name):
                write(self.folder / name, "mine\n")
                self.assertRefused(self.run_dev("lane-ready", "SW-12"), name)
                self.assertEqual(self.git("branch", "--show-current", folder=self.folder), "lane/SW-9")
                self.git("checkout", "-q", ".", folder=self.folder)
        self.assertEqual((self.folder / "untracked.txt").read_text(), "mine\n")
        self.assertEqual(self.called(), "")

    def test_commits_on_no_branch_are_not_left_behind(self):
        self.git("switch", "-q", "--detach", folder=self.folder)
        self.commit("nowhere else", folder=self.folder)
        self.assertRefused(self.run_dev("lane-ready", "SW-12"), "on no branch")

    def test_the_main_checkout_and_other_folders_are_refused(self):
        self.assertRefused(self.run_dev("lane-ready", "--folder", self.repo, "SW-12"), "main checkout")
        self.assertRefused(self.run_dev("lane-ready", "--folder", self.scratch, "SW-12"), "no checkout")
        self.assertRefused(self.run_dev("lane-ready", "SW-12", "nothing"), "neither a branch")
        self.assertRefused(self.run_dev("lane-ready", "SW-14", "other/branch"), "there is no folder")

    def test_a_failed_build_leaves_no_state(self):
        write(self.scratch / "lane-12/STATE.md", "old")
        done = self.run_dev("lane-ready", "SW-12", FAIL_ON="build --release")
        self.assertEqual(done.returncode, 1)
        self.assertFalse((self.scratch / "lane-12/STATE.md").exists())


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
