#!/usr/bin/env python3
"""Tests for dev/hooks/cargo-check-merge, in a small repository with a cargo of
its own: python3 dev/cargo-check-merge_test.py"""

import os
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

HOOK = Path(__file__).resolve().parent / "hooks/cargo-check-merge"


class CargoCheckMerge(unittest.TestCase):
    def merge(self, crates, cargo, **env):
        """What the hook says of a merge that changes `crates`."""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        repo = Path(folder.name).resolve() / "repo"
        bin_folder = repo.parent / "bin"
        bin_folder.mkdir()
        (bin_folder / "cargo").write_text(f"#!/bin/sh\n{cargo}\n")
        (bin_folder / "cargo").chmod(0o755)
        for name in crates:
            (repo / "crates" / name / "src").mkdir(parents=True)
            (repo / "crates" / name / "Cargo.toml").write_text(f'[package]\nname = "stitchwort-{name}"\n')
            (repo / "crates" / name / "src/lib.rs").write_text("")
        env = {**os.environ, "PATH": f"{bin_folder}:{os.environ['PATH']}", **env}
        for command in (["init", "-q"],
                        ["-c", "user.name=T", "-c", "user.email=t@example.com", "-c", "core.hooksPath=/dev/null",
                         "commit", "-q", "--allow-empty", "-m", "ours"],
                        ["add", "."]):
            subprocess.run(["git", *command], cwd=repo, check=True, env=env)
        return subprocess.run(["bash", str(HOOK)], cwd=repo, env=env, capture_output=True, text=True)

    def test_the_time_goes_by_the_number_of_crates(self):
        self.assertIn("1 crates, for up to 120 s", self.merge(["core"], "exit 0").stdout)
        ran = self.merge(["cli", "core", "driver", "elab", "lsp", "rt"], 'echo "$*"; exit 0')
        self.assertIn("6 crates, for up to 270 s", ran.stdout)
        self.assertEqual(ran.returncode, 0)

    def test_a_check_that_hangs_is_stopped_and_the_merge_let_through(self):
        start = time.monotonic()
        ran = self.merge(["core"], "exec sleep 60", HOOK_BUDGET="1")
        self.assertLess(time.monotonic() - start, 20)
        self.assertEqual(ran.returncode, 0)
        self.assertIn("over 1 s on `cargo check --all-targets -p stitchwort-core`; merge let through", ran.stderr)

    def test_a_merge_that_does_not_build_is_refused(self):
        ran = self.merge(["core"], "echo 'error: no such function'; exit 101")
        self.assertEqual(ran.returncode, 1)
        self.assertIn("no such function", ran.stderr)


if __name__ == "__main__":
    unittest.main()
