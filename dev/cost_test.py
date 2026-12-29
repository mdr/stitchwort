#!/usr/bin/env python3
"""Tests of dev/cost.py: `python3 dev/cost_test.py`."""

import subprocess
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import cost  # noqa: E402


class Cost(unittest.TestCase):
    def test_a_filter_of_and_picks_what_nextest_would(self):
        picks = cost.picked_by(
            ["-E", "package(stitchwort-cli) & binary(tools) & test(/^kernel_dump::traces_/)"]
        )
        self.assertTrue(picks("kernel_dump::traces_a_rewrite"))
        self.assertFalse(picks("other::kernel_dump::traces_a_rewrite"))
        both = cost.picked_by(["-E", "package(a) & test(one) & test(=two::one)"])
        self.assertTrue(both("two::one"))
        self.assertFalse(both("three::one"))

    def test_another_filter_is_left_to_nextest(self):
        for text in [
            "package(a) & (test(one) | test(two))",
            "package(a) - test(one)",
            "package(a) & not test(one)",
            "package(a) & test(#one*)",
            "package(a) & default()",
        ]:
            self.assertIsNone(cost.picked_by(["-E", text]), text)

    def test_what_is_built_again_and_why(self):
        self.assertIsNone(cost.to_build("tools", "stitchwort-cli", []))
        self.assertIn("isn't built yet", cost.to_build("tools", "stitchwort-cli", None))
        said = cost.to_build("tools", "stitchwort-cli", ["crates/elab/src/dot.rs"])
        self.assertIn("compiles elab and what uses them", said)
        own = cost.to_build("tools", "stitchwort-cli", ["crates/cli/tests/tools/main.rs"])
        self.assertIn("only the test itself", own)

    def test_how_long_and_how_many(self):
        times = {"a::b one": 2.0, "a::b two": 3.0}
        self.assertEqual(
            cost.how_many(["a::b one", "a::b two", "a::b new"], times, stale=True),
            "3 tests (as last built), 5 s in all when last timed without 1 never timed",
        )

    def test_only_tests_that_load_the_library_are_told_of_its_cache(self):
        self.assertIsNone(cost.library(["stitchwort-core"]))

    def test_it_never_fails_the_task(self):
        tool = Path(__file__).with_name("run-cost")
        ran = subprocess.run(
            [sys.executable, str(tool), "-p", "no-such-package", "--", "-E", "((("],
            capture_output=True, text=True,
        )
        self.assertEqual(ran.returncode, 0)
        self.assertTrue(ran.stderr.startswith("cost: "), ran.stderr)
        self.assertEqual(ran.stdout, "")


if __name__ == "__main__":
    unittest.main()
