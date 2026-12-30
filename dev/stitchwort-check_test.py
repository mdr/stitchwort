#!/usr/bin/env python3
"""Tests for dev/hooks/stitchwort-check, in a small repository with a compiler
that is a script: python3 dev/stitchwort-check_test.py"""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

HOOK = Path(__file__).resolve().parent / "hooks/stitchwort-check"
EXAMPLES = ["examples/accept/one.sw", "examples/accept/two.sw"]


class StitchwortCheck(unittest.TestCase):
    def commit(self, compiler, files=EXAMPLES, **env):
        """What the hook says of a commit of `files`, by a `compiler` that is
        the body of a script, or None."""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        repo = Path(folder.name).resolve()
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        for file in files:
            (repo / file).parent.mkdir(parents=True, exist_ok=True)
            (repo / file).write_text("")
        if compiler is not None:
            path = repo / "target/release/stitchwort"
            path.parent.mkdir(parents=True)
            path.write_text(f"#!/bin/sh\n{compiler}\n")
            path.chmod(0o755)
        kept = {k: v for k, v in os.environ.items() if k != "CARGO_BUILD_TARGET"}
        ran = subprocess.run(["bash", str(HOOK), *files], cwd=repo, env={**kept, **env},
                             capture_output=True, text=True)
        return ran.returncode, ran.stderr

    def test_a_check_that_passes_says_nothing(self):
        self.assertEqual(self.commit("exit 0"), (0, ""))

    def test_errors_refuse_the_commit(self):
        code, said = self.commit("echo '1 error: in `x`' >&2; exit 1")
        self.assertEqual(code, 1)
        self.assertNotIn("NOT CHECKED", said)

    def test_what_a_compiler_that_does_not_fit_leaves_is_said_not_to_be_checked(self):
        for fault in ("[E-INTERNAL] Error: the prelude doesn't declare `x`", "[E-STD-BROKEN] Error: x"):
            code, said = self.commit(f'echo "{fault}" | tr x y >&2; exit 1')
            self.assertEqual(code, 0, said)
            self.assertIn("NOTHING WAS CHECKED. NOT CHECKED", said)
            for file in ("one.sw", "two.sw"):
                self.assertIn(f"examples/accept ({file}): ", said)
        code, said = self.commit("case $2 in one.sw) echo E-INTERNAL; exit 1;; esac")
        self.assertEqual(code, 0)
        self.assertNotIn("NOTHING WAS CHECKED", said)
        self.assertIn("examples/accept (one.sw): ", said)
        self.assertNotIn("(two.sw)", said)

    def test_a_library_that_the_commit_breaks_refuses_it(self):
        files = [*EXAMPLES, "crates/elab/src/std/List/List.sw"]
        self.assertEqual(self.commit("echo '[E-STD-BROKEN] Error: x'; exit 1", files)[0], 1)

    def test_what_there_was_no_time_for_is_named(self):
        code, said = self.commit("exec sleep 30", HOOK_BUDGET="1")
        self.assertEqual(code, 0)
        self.assertIn("(one.sw): it took more than was left of the 1 s", said)
        self.assertIn("(two.sw): no time was left of the 1 s", said)

    def test_no_compiler_at_all(self):
        code, said = self.commit(None)
        self.assertEqual(code, 0)
        self.assertIn("NOTHING WAS CHECKED", said)


if __name__ == "__main__":
    unittest.main()
