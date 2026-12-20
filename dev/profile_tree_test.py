#!/usr/bin/env python3
"""Tests for dev/profile_tree.py. Run: python3 -I dev/profile_tree_test.py"""
import importlib.util
import os
import tempfile
import unittest

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("profile_tree", os.path.join(here, "profile_tree.py"))
profile_tree = importlib.util.module_from_spec(spec)
spec.loader.exec_module(profile_tree)

# Two threads: a main thread that only waits and a worker that calls `go`
# twice under `run` (so the two calls merge) with a recursive `walk` inside,
# the last frame of the deepest stack cut short.
REPORT = """Analysis of sampling x (pid 1)
Call graph:
    100 Thread_1   DispatchQueue_1: com.apple.main-thread  (serial)
    + 100 start  (in dyld) + 1  [0x1]
    +   100 __ulock_wait  (in libsystem_kernel.dylib) + 8  [0x2]
    100 Thread_2
    + 100 thread_start  (in libsystem_pthread.dylib) + 8  [0x3]
    +   100 run  (in x) + 4  [0x4]
    +     60 go  (in x) + 4  [0x5]
    +     : 60 walk  (in x) + 4  [0x6]
    +     :   50 walk  (in x) + 4  [0x6]
    +     :     50 leaf  (in x) + 4  [0x7]
    +     30 go  (in x) + 40  [0x8]
    +     : 30 other  (in x) + 4  [0x9]
    +     10 helper  (in x) + 4  [0xa]

Total number in stack (recursive counted multiple, when >=5):
"""


class Tree(unittest.TestCase):
    def setUp(self):
        f = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
        f.write(REPORT)
        f.close()
        self.path = f.name
        self.threads = profile_tree.read_threads(self.path)

    def tearDown(self):
        os.remove(self.path)

    def test_busiest_thread_skips_the_waiting_one(self):
        self.assertEqual(len(self.threads), 2)
        self.assertEqual(self.threads[profile_tree.busiest(self.threads)][0], "Thread_2")

    def test_calls_merge_by_name_along_the_path(self):
        root = profile_tree.build(self.threads[1][2])
        go = root.kids["thread_start"].kids["run"].kids["go"]
        self.assertEqual((go.incl, go.self_), (90, 0))
        self.assertEqual(go.kids["walk"].self_, 10)
        self.assertEqual(go.kids["walk"].kids["walk"].kids["leaf"].self_, 50)
        self.assertEqual(root.kids["thread_start"].kids["run"].self_, 0)

    def test_under_merges_outermost_matches(self):
        root = profile_tree.under(profile_tree.build(self.threads[1][2]), "walk")
        walk = root.kids["walk"]
        self.assertEqual(walk.incl, 60)
        self.assertEqual(walk.kids["walk"].incl, 50)

    def test_a_missing_ancestor_attaches_to_the_nearest_one(self):
        rows = [(1, 10, "a"), (4, 10, "deep")]
        root = profile_tree.build(rows)
        self.assertEqual(root.kids["a"].kids["deep"].incl, 10)

    def test_render_marks_the_cut_and_hides_the_small(self):
        rows = self.threads[1][2]
        root = profile_tree.build(rows)
        deepest = max(d for d, _, _ in rows)
        out = "\n".join(profile_tree.render(root, root.incl, 20, 20, deepest))
        self.assertIn("[cut?]", out)  # `leaf` is the deepest, all self time
        self.assertIn("... below 20%", out)  # helper is 10%
        self.assertNotIn("helper", out)


if __name__ == "__main__":
    unittest.main()
