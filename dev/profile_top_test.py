#!/usr/bin/env python3
"""Tests for dev/profile_top.py's --pc-map folding. Run: python3 -I dev/profile_top_test.py"""
import gzip
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("profile_top", os.path.join(here, "profile_top.py"))
profile_top = importlib.util.module_from_spec(spec)
spec.loader.exec_module(profile_top)
SCRIPT = os.path.join(here, "profile_top.py")

MAP = {"bodies": [{
    "symbol": "Main.f#3",
    "size": 40,
    "instrs": ["Switch", "Call", "Return"],
    "stretches": [[0, 8, None, "prologue"], [8, 16, 0, "work"], [16, 20, 1, "check"],
                  [20, 24, 1, "call"], [24, 28, None, "untagged"], [28, 40, 2, "return"]],
}]}


class Fold(unittest.TestCase):
    def test_samples_fold_into_parts_and_instructions(self):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            json.dump(MAP, f)
        try:
            body = profile_top.load_pc_map(f.name)["Main.f#3"]
        finally:
            os.unlink(f.name)
        samples = [(0, 1), (12, 2), (16, 3), (23, 1), (24, 5), (39, 4), (40, 7)]
        parts, pcs, pc_parts, moved = profile_top.fold(samples, body)
        # 24 is the first byte after the call at 20..24: its sample is the call's.
        self.assertEqual(parts, {"prologue": 1, "work": 2, "check": 3, "call": 6, "return": 4,
                                 "outside the map": 7})
        self.assertEqual(pcs, {0: 2, 1: 9, 2: 4})
        self.assertEqual(pc_parts[1], {"check": 3, "call": 6})
        self.assertEqual(moved, {1: 5})

    def test_no_move_without_a_call_before(self):
        body = (40, ["A", "B"], [0, 8], [(8, 0, "work"), (16, 1, "check")])
        _, pcs, _, moved = profile_top.fold([(8, 3)], body)
        self.assertEqual(pcs, {1: 3})
        self.assertEqual(moved, {})


class UnderLoop(unittest.TestCase):
    EXE = "prog"

    def stack(self, *names):
        return [(n, self.EXE) for n in names]

    def test_function_with_loop_beneath_is_marked(self):
        # Innermost first: the continuation's body, the loop, the handler's
        # definition, the outer loop, main.
        frames = self.stack("Main.rest#2", "rt_loop", "Main.parse#7", "Main.main#1", "rt_loop")
        self.assertEqual(profile_top.under_loop_names(frames, self.EXE), {"Main.parse#7", "Main.main#1"})

    def test_plain_calls_are_not_marked(self):
        frames = self.stack("Main.leaf#3", "Main.parse#7", "Main.main#1", "rt_loop")
        self.assertEqual(profile_top.under_loop_names(frames, self.EXE), set())

    def test_runtime_functions_are_not_marked(self):
        frames = [("rt_loop", self.EXE), ("Runner::drive", self.EXE), ("start", "libsystem_c.dylib")]
        self.assertEqual(profile_top.under_loop_names(frames, self.EXE), set())


class Focus(unittest.TestCase):
    NAMES = ["Aoc.Year2024.Day09.parseDiskMap#221", "Aoc.Year2024.Day09.parseDiskMap/lambda3#222",
             "Aoc.Year2024.Day09.parseDiskMapX#9", "Std.List.get#67", "Std.List.getOr#68"]

    def test_exact_name_matches_numbered_bodies_only(self):
        found, how = profile_top.match_focus("Aoc.Year2024.Day09.parseDiskMap", self.NAMES)
        self.assertEqual(found, self.NAMES[:2])
        self.assertEqual(how, "name")

    def test_substring_fallback_finds_several_definitions(self):
        found, how = profile_top.match_focus("parseDiskMap", self.NAMES)
        self.assertEqual(found, sorted(self.NAMES[:3]))
        self.assertEqual(how, "substring")

    def test_no_match_is_empty(self):
        self.assertEqual(profile_top.match_focus("Aoc.Day9.nothing", self.NAMES)[0], [])

    def test_miss_exits_listing_closest_names(self):
        with self.assertRaises(SystemExit) as cm:
            profile_top.fail_no_match("--focus", "Std.List.gt", self.NAMES)
        self.assertIn("Std.List.get#67", str(cm.exception))
        self.assertNotEqual(cm.exception.code, 0)


def write_report(folder, samples):
    """Write a minimal samply profile (JSON gzip plus its symbols file) with
    the given `(frames, weight)` samples, frames innermost first."""
    names = sorted({n for frames, _ in samples for n in frames})
    frame_id = {n: i for i, n in enumerate(names)}
    stacks, frame_col, prefix_col = {}, [], []

    def stack_node(frames):
        if not frames:
            return None
        key = tuple(frames)
        if key not in stacks:
            prefix = stack_node(frames[1:])
            stacks[key] = len(frame_col)
            frame_col.append(frame_id[frames[0]])
            prefix_col.append(prefix)
        return stacks[key]

    stack_ids = [stack_node(frames) for frames, _ in samples]
    weights = [w for _, w in samples]
    profile = {
        "libs": [{"debugName": "prog"}],
        "threads": [{
            "name": "Thread_main",
            "processName": "prog",
            "samples": {"length": len(samples), "stack": stack_ids, "weight": weights},
            "frameTable": {"length": len(names), "func": list(range(len(names))),
                           "address": [i * 16 for i in range(len(names))]},
            "stackTable": {"frame": frame_col, "prefix": prefix_col},
            "funcTable": {"resource": [0] * len(names)},
            "resourceTable": {"lib": [0]},
        }],
    }
    syms = {
        "string_table": names,
        "data": [{"debug_name": "prog",
                  "symbol_table": [{"rva": i * 16, "size": 16, "symbol": i}
                                   for i in range(len(names))]}],
    }
    path = os.path.join(folder, "report.json.gz")
    with gzip.open(path, "wt") as f:
        json.dump(profile, f)
    with open(os.path.join(folder, "report.json.syms.json"), "w") as f:
        json.dump(syms, f)
    return path


class Callers(unittest.TestCase):
    def run_cli(self, samples, *args):
        with tempfile.TemporaryDirectory() as folder:
            path = write_report(folder, samples)
            done = subprocess.run([sys.executable, "-I", SCRIPT, path, *args],
                                  capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        return done.stdout

    def test_two_callers_with_different_counts(self):
        samples = [
            (["Main.leaf#1", "Main.f#2", "Main.a#6", "Main.main#0"], 4),
            (["Main.leaf#1", "Main.f#2", "Main.b#7", "Main.main#0"], 1),
        ]
        out = self.run_cli(samples, "--callers", "Main.f")
        a = "  80.0%  4  Main.a#6 -> Main.f#2"
        b = "  20.0%  1  Main.b#7 -> Main.f#2"
        self.assertIn(a, out)
        self.assertIn(b, out)
        self.assertLess(out.index(a), out.index(b))

    def test_recursion_reports_nearest_non_frame_caller(self):
        samples = [
            (["Main.f#2", "Main.helper#3", "Main.f#2", "Main.main#0"], 3),
            (["Main.f#2", "Main.f#2", "Main.main#0"], 1),
        ]
        out = self.run_cli(samples, "--callers", "Main.f")
        self.assertIn(" 100.0%  4  Main.main#0 -> Main.f#2", out)
        self.assertIn("  75.0%  3  Main.helper#3 -> Main.f#2", out)
        self.assertNotIn("Main.f#2 -> Main.f#2", out)

    def test_callers_depth_walks_two_levels(self):
        samples = [
            (["Main.leaf#1", "Main.g#5", "Main.mid#8", "Main.top#9"], 5),
            (["Main.leaf#1", "Main.g#5", "Main.mid#8", "Main.other#10"], 2),
        ]
        out = self.run_cli(samples, "--callers", "Main.g", "--callers-depth", "2")
        self.assertIn("  71.4%  5  Main.top#9 -> Main.mid#8 -> Main.g#5", out)
        self.assertIn("  28.6%  2  Main.other#10 -> Main.mid#8 -> Main.g#5", out)


class SampleReport(unittest.TestCase):
    def test_sample_text_report_points_at_profile_tree(self):
        with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
            f.write("Analysis of sampling process 123 every 1 millisecond\n")
            f.write("Call graph:\n")
            f.write("    100 Thread_0\n")
            path = f.name
        try:
            done = subprocess.run([sys.executable, "-I", SCRIPT, path],
                                  capture_output=True, text=True)
        finally:
            os.unlink(path)
        self.assertNotEqual(done.returncode, 0)
        self.assertNotIn("Traceback", done.stderr)
        self.assertIn("python3 -I dev/profile_tree.py", done.stderr)
        self.assertIn("--under FRAME", done.stderr)


if __name__ == "__main__":
    unittest.main()
