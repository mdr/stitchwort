#!/usr/bin/env python3
"""Tests of dev/cost.py: `python3 dev/cost_test.py`."""

import re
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
        self.assertTrue(picks("stitchwort-cli", "tools", "kernel_dump::traces_a_rewrite"))
        self.assertFalse(picks("stitchwort-cli", "tools", "other::kernel_dump::traces_a"))
        self.assertFalse(picks("stitchwort-cli", "server", "kernel_dump::traces_a_rewrite"))
        both = cost.picked_by(["-E", "package(a) & test(one) & test(=two::one)"])
        self.assertTrue(both("a", "b", "two::one"))
        self.assertFalse(both("a", "b", "three::one"))

    def test_or_not_and_less_are_read(self):
        def picked(text):
            picks = cost.reader(text)
            return [name for name in ["x::one", "x::two", "y::(three)"] if picks("a", "b", name)]

        self.assertEqual(picked("package(a) & (test(one) | test(=x::two))"), ["x::one", "x::two"])
        self.assertEqual(picked("test(one) + package(a) & test(two)"), ["x::one", "x::two"])
        self.assertEqual(picked("package(a) - test(one) - test(two)"), ["y::(three)"])
        self.assertEqual(picked("package(a) and not test(/one|two/)"), ["y::(three)"])
        self.assertEqual(picked("!(test(one) or test(two)) & test(/\\(three\\)$/)"), ["y::(three)"])
        self.assertEqual(picked("kind(lib)"), [])
        self.assertTrue(cost.reader("kind(lib)")("stitchwort-elab", "stitchwort_elab", "one"))

    def test_another_filter_is_left_to_nextest(self):
        for text in [
            "package(a) & (test(one)",
            "package(a) test(one)",
            "package(a*) & test(one)",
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

    def test_the_long_ones_are_named_and_the_longest_first(self):
        slow = "stitchwort-cli::tools trial_edits::trial_edits_compares_an_edited_library_with_the_original"
        times = {"a::b one": cost.Timed(2), "a::b two": cost.Timed(31, "2026-11-10")}
        said = cost.long_ones(["a::b one", "a::b two", slow], times, cold=False)
        self.assertIn("2 of them are long, trial_edits::", said)
        self.assertIn("(never timed), two (31 s on 2026-11-10); leave out", said)
        self.assertTrue(said.endswith(f"`- test(={slow.split(' ')[1]})`"), said)
        self.assertIsNone(cost.long_ones(["a::b one", "a::b new"], times, cold=True))

    def test_one_that_only_waits_for_the_library_is_named_while_that_is_cold(self):
        waits = "stitchwort-driver::proofs eta_hold::one"
        times = {waits: cost.Timed(4)}
        self.assertIsNone(cost.long_ones([waits], times, cold=False))
        self.assertIn("eta_hold::one (4 s)", cost.long_ones([waits], times, cold=True))

    def test_a_test_that_compares_whole_libraries_is_marked_as_long(self):
        found = []
        for path in (cost.ROOT / "crates/cli/tests").rglob("*.rs"):
            folder, *rest = path.relative_to(cost.ROOT / "crates/cli/tests").parts
            for body in path.read_text().split("#[test]\n")[1:]:
                body = body.split("\n}\n")[0]
                if '"trial-edits"' in body and '"--std-dir"' in body:
                    name = re.search(r"fn (\w+)", body)[1]
                    found.append((folder, "::".join([*rest]).removesuffix(".rs") + "::" + name))
        self.assertTrue(found)
        for binary, name in found:
            self.assertTrue(cost.marked_long("stitchwort-cli", binary, name),
                            f"{name} is in no override of .config/nextest.toml with 30 minutes")

    def test_unit_tests_alone_build_no_other_binary(self):
        self.assertEqual(cost.built_for("stitchwort-core", None, True), ["stitchwort_core"])
        self.assertEqual(cost.built_for("stitchwort-core", "it", False), ["it"])
        self.assertIn("it", cost.built_for("stitchwort-core", None, False))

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
