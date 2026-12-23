"""cycles.py's bookkeeping: python3 -I test_cycles.py

Nothing is built or timed: the runner is a fake that returns `time -l` text.
"""

import importlib.util
import subprocess
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("cycles", HERE / "cycles.py")
cycles = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cycles)
compare = cycles.compare


def time_text(cycle, instructions=100, memory=2 * 2**20):
    return (f"  {memory}  maximum resident set size\n"
            f"  {instructions}  instructions retired\n  {cycle}  cycles elapsed\n")


class Fake:
    def __init__(self, name, set_="core", style="P/P"):
        self.name, self.set, self.style, self.expected = name, set_, style, b"ok\n"


class Measure(unittest.TestCase):
    def test_runners_alternate_and_the_least_is_kept(self):
        order = []
        counts = iter([30, 70, 10, 90, 20, 50])

        def run(program, command, wrapper):
            order.append(command)
            return subprocess.CompletedProcess([], 0, b"ok\n", time_text(next(counts)).encode())

        commands = {("p", "lean"): "lean", ("p", "sw"): "sw"}
        with mock.patch.object(compare, "run_wrapped", run), mock.patch("builtins.print"):
            best, errors = cycles.measure([Fake("p")], ["lean", "sw"], commands, 3)
        self.assertEqual(order, ["lean", "sw"] * 3)
        self.assertEqual(best["p", "lean"]["cycles"], 10)
        self.assertEqual(best["p", "sw"]["cycles"], 50)
        self.assertEqual(errors, {})

    def test_a_wrong_answer_drops_the_pair(self):
        def run(program, command, wrapper):
            return subprocess.CompletedProcess([], 0, b"no\n", time_text(1).encode())

        with mock.patch.object(compare, "run_wrapped", run), mock.patch("builtins.print"):
            best, errors = cycles.measure([Fake("p")], ["sw"], {("p", "sw"): "sw"}, 3)
        self.assertEqual(best, {})
        self.assertEqual(errors, {("p", "sw"): "output differs from expected.txt"})


class Report(unittest.TestCase):
    def test_null_is_subtracted_and_mixed_rows_are_swapped_or_listed(self):
        programs = [Fake("null"), Fake("a"), Fake("b", style="E/P"), Fake("b-plain", "wide"),
                    Fake("c", "general", "E/E")]
        cycle = {"null": (10, 10), "a": (110, 210), "b": (110, 1010), "b-plain": (110, 810), "c": (110, 410)}
        best = {
            (name, kind): {"cycles": value, "instructions": value, "memory": 3 * 2**20}
            for name, pair in cycle.items()
            for kind, value in zip(["lean", "sw"], pair)
        }
        text = cycles.report(programs, ["lean", "sw"], best)
        self.assertIn("| a | P/P | 100 | 200 (2.00x) |", text)
        self.assertIn("| b | E/P mixed | 100 | 1.00 k (10.00x) |", text)
        self.assertIn("| a | P/P | 3 MB | 3 MB (1.00x) |", text)
        self.assertIn("| core | 4.47x (2 programs) |", text)
        # a is 2x and b-plain stands in for b at 8x.
        self.assertIn("| core, like for like | 4.00x (2 programs) |", text)
        self.assertIn("b-plain for b.", text)
        self.assertIn("| core P/P | 2.00x (1 programs) |", text)
        self.assertIn("| general E/E | 4.00x (1 programs) |", text)
        self.assertNotIn("core E/P", text)
        self.assertIn("Mixed, listed and in no style mean: b (E/P).", text)


class Programs(unittest.TestCase):
    """programs.toml itself."""

    @classmethod
    def setUpClass(cls):
        cls.config = compare.tomllib.loads((HERE / "programs.toml").read_text())

    def test_every_entry_has_a_valid_style_and_lean_program(self):
        for name, entry in self.config.items():
            with self.subTest(name), mock.patch.object(compare, "scaled_input", lambda *a: None):
                program = compare.Program(name, entry)
                if "lean" in entry:
                    self.assertTrue(program.lean_file.exists())

    def test_a_shared_lean_program(self):
        with mock.patch.object(compare, "scaled_input", lambda *a: None):
            twin = compare.Program("scan-plain", self.config["scan-plain"])
        self.assertEqual((twin.lean_exe, twin.lean_file.name), ("scan", "Scan.lean"))

    def test_bad_style(self):
        with self.assertRaisesRegex(ValueError, "style"):
            compare.Program("scan", {"stitchwort": "x.sw", "style": "E"})

    def test_selecting_a_set_takes_its_plain_twins(self):
        names = cycles.select(self.config, [], ["core"])
        self.assertEqual(names[0], "null")
        self.assertIn("dijkstra-plain", names)
        self.assertIn("bridge-plain", names)
        self.assertIn("scan-plain", names)
        self.assertNotIn("scan-mechanical", names)
        self.assertNotIn("rbmap", names)


if __name__ == "__main__":
    unittest.main()
