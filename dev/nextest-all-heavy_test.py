#!/usr/bin/env python3
"""The all tier's two nextest profiles partition it: `all` is everything but
the heavy set and `all-heavy` is the heavy set, written out twice in
.config/nextest.toml (it has no named filters). Fails when the two copies of
the set differ, and when the default profile stops leaving out exactly the
heavy set's two memory-heavy nesting tests, which a lane's run must not take.
Run: python3 dev/nextest-all-heavy_test.py"""
import os
import re
import tomllib
import unittest

here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "..", ".config", "nextest.toml"), "rb") as f:
    PROFILES = tomllib.load(f)["profile"]


def squash(text):
    return re.sub(r"\s+", " ", text).strip()


def exact_names(filterset):
    """The names a filterset requires exactly, `test(=name)`, sorted."""
    return sorted(re.findall(r"test\(=([^)]*)\)", filterset))


class AllHeavy(unittest.TestCase):
    def test_all_is_everything_but_the_heavy_set(self):
        heavy = squash(PROFILES["all-heavy"]["default-filter"])
        rest = squash(PROFILES["all"]["default-filter"])
        self.assertEqual(rest, f"all() - {heavy}")

    def test_the_heavy_set_is_not_empty(self):
        self.assertIn("differential::", PROFILES["all-heavy"]["default-filter"])

    def test_the_default_profile_leaves_out_the_memory_heavy_nesting_tests(self):
        # Without the subtraction a filter for `nesting::` starts them, 5.8 GB
        # and past 3 GB (SW-6557, SW-6883); nothing else may be left out.
        default = squash(PROFILES["default"]["default-filter"])
        self.assertTrue(default.startswith("all() - ("), default)
        self.assertEqual(
            exact_names(default), ["nesting::long_blocks", "nesting::long_pattern_blocks"]
        )


if __name__ == "__main__":
    unittest.main()
