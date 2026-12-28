#!/usr/bin/env python3
"""Tests for dev/wrong-arms, with a compiler that is a script. Run:
python3 dev/wrong-arms_test.py"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "wrong-arms"

# `check` of a file whose mistakes are marked: EXTRA may leave some out, or
# add others. `lines` are the numbered lines, `told` the lines to report.
COMPILER = """#!{python}
import sys
path = sys.argv[-1]
lines = list(enumerate(open(path).read().splitlines(), 1))
told = [n for n, line in lines if line.endswith("-- wrong")]
{extra}
for n in told:
    print(f"[E-TYPE-MISMATCH] Error: type mismatch\\n    ╭─[ {{path}}:{{n}}:3 ]")
sys.exit(bool(told))
"""


class T(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def compiler(self, extra=""):
        path = self.folder / f"stitchwort{len(list(self.folder.iterdir()))}"
        path.write_text(COMPILER.format(python=sys.executable, extra=extra))
        os.chmod(path, 0o755)
        return str(path)

    def rows(self, *arguments):
        """The table's rows as numbers, and the lines after it."""
        command = [sys.executable, str(SCRIPT), "--out", str(self.folder / "out"), "--count", "20", *arguments]
        done = subprocess.run(command, capture_output=True, text=True, timeout=60)
        self.assertEqual(done.returncode, 0, done.stderr)
        lines = done.stdout.splitlines()
        rows = {}
        for line in lines[1:]:
            words = line.split()
            if words[1:2] not in (["performing"], ["pure"]):
                break
            keys = ("definitions", "refused", "stopped", "mistakes", "untold", "blamed", "again")
            rows[words[0], words[1]] = dict(zip(keys, map(int, words[2:])))
        return rows, lines[1 + len(rows) :]

    def total(self, rows, key, which="first"):
        return sum(row[key] for (name, _), row in rows.items() if name == which)

    def test_a_compiler_that_tells_every_mistake_has_no_worst_case(self):
        rows, after = self.rows("--conditions", "0", self.compiler())
        self.assertEqual(self.total(rows, "definitions"), 20)
        self.assertGreaterEqual(self.total(rows, "mistakes"), 20)
        for key in ("refused", "stopped", "untold", "blamed", "again"):
            self.assertEqual(self.total(rows, key), 0, key)
        self.assertEqual(len(after), 1, after)

    def test_what_is_left_out_blamed_and_repeated_is_counted(self):
        good = self.compiler()
        # The first mistake is left out, the next one told twice more, and a
        # signature blamed, all in the file with mistakes.
        bad = self.compiler("if told: told = told[1:] + 2 * told[1:2] + [n for n, l in lines if l.startswith('def d3 ')]")
        rows, after = self.rows("--conditions", "0", good, bad)
        self.assertEqual(self.total(rows, "untold"), 0)
        self.assertEqual([self.total(rows, k, "second") for k in ("untold", "blamed", "again")], [1, 1, 2])
        self.assertTrue(after[0].startswith("second: --seed 3 --count 1"), after)

    def test_a_definition_that_crashes_the_check_is_found_and_the_rest_counted(self):
        crash = self.compiler("if told and any(l.startswith('def d7 ') for _, l in lines): sys.exit(134)")
        rows, after = self.rows(crash)
        self.assertEqual(self.total(rows, "stopped"), 1)
        self.assertEqual(self.total(rows, "definitions"), 19)
        self.assertTrue(after[0].startswith("first: --seed 7 --count 1"), after)
        self.assertIn("stopped", after[0])

    def test_a_definition_whose_right_version_is_refused_is_left_out(self):
        picky = self.compiler("told = told or [n for n, l in lines if l.startswith('def d5 ')]")
        rows, _ = self.rows("--conditions", "0", picky)
        self.assertEqual(self.total(rows, "refused"), 1)
        self.assertEqual(self.total(rows, "definitions"), 19)

    def test_the_seeds_each_compiler_refuses_are_named(self):
        picky = self.compiler("told = told or [n for n, l in lines if l.startswith('def d5 ')]")
        crash = self.compiler("if told and any(l.startswith('def d7 ') for _, l in lines): sys.exit(134)")
        rows, _ = self.rows("--conditions", "0", picky, crash)
        seeds = json.loads((self.folder / "out/seeds.json").read_text())
        self.assertEqual([seeds[n]["refused"] for n in ("first", "second")], [[5], []])
        self.assertEqual([seeds[n]["wrong_stopped"] for n in ("first", "second")], [[], [7]])
        self.assertEqual(seeds["first"]["right_stopped"], [])
        tallies = seeds["first"]["tally"]
        self.assertEqual(sorted(map(int, tallies)), list(range(1, 21)))
        mistakes = sum(m for seed, (m, *_) in tallies.items() if seed != "5")
        self.assertEqual(mistakes, self.total(rows, "mistakes"))

    def test_a_worst_case_is_made_again_by_its_seed_alone(self):
        silent = self.compiler("told = told[:1]")
        self.rows("--worst", "20", silent)
        kept = self.folder / "out/worst"
        first = {p.name: p.read_text() for p in kept.iterdir()}
        wrong, right = first["d12.sw"].splitlines(), first["d12-right.sw"].splitlines()
        self.assertEqual(len(wrong), len(right))
        for a, b in zip(wrong, right):
            self.assertEqual(a != b, a.endswith("-- wrong"), a)
        self.rows("--seed", "12", "--count", "1", self.compiler("told = [1]*0"))
        again = (self.folder / "out/first/wrong.sw").read_text()
        self.assertEqual(again.splitlines(), wrong)


if __name__ == "__main__":
    unittest.main()
