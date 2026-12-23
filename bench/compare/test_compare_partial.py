"""Partial results and --resume: python3 -I test_compare_partial.py

Nothing is timed or checked for real: `check_all` and `hyperfine` are replaced,
so the tests exercise compare.py's bookkeeping only.
"""

import contextlib
import importlib.util
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("compare", HERE / "compare.py")
compare = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compare)

COMMIT = "abc1234"
MEDIANS = {("null", "run"): 0.1, ("alpha", "run"): 1.1, ("beta", "run"): 2.1,
           ("null", "native"): 0.0, ("alpha", "native"): 2.0, ("beta", "native"): 8.0,
           ("null", "lean"): 0.0, ("alpha", "lean"): 1.0, ("beta", "lean"): 1.0}


class PartialResults(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.here = self.root / "bench" / "compare"
        for name in ("null", "alpha", "beta"):
            (self.here / name).mkdir(parents=True)
            (self.here / name / "expected.txt").write_text("ok\n")
        (self.here / "programs.toml").write_text(
            '[null]\nstyle = "P/P"\nstitchwort = "null.sw"\n'
            '[alpha]\nstyle = "P/P"\nstitchwort = "alpha.sw"\n'
            '[beta]\nstyle = "E/P"\nstitchwort = "beta.sw"\n'
        )
        self.out = self.root / "target" / "compare"
        self.timed = []
        self.shots = []
        self.checked = []
        for attr, value in [
            ("HERE", self.here),
            ("OUT", self.out),
            ("git_commit", lambda: COMMIT),
            ("gather_versions", lambda: {"python3": "test"}),
            ("have", lambda tool: True),
            ("check_all", self.fake_check),
            ("hyperfine", self.fake_hyperfine),
        ]:
            patcher = mock.patch.object(compare, attr, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def fake_check(self, programs, runners, sw, skip=frozenset()):
        pairs = [(p.name, r) for p in programs for r in runners]
        self.checked.append((pairs, set(skip)))
        return {(name, runner): ("ok", 0.0, "") for name, runner in pairs}, {"lean": 1.0}

    def fake_hyperfine(self, program, runners, runs, scratch):
        self.shots.append((program.name, self.snapshot()))
        results = {}
        for runner in runners:
            self.timed.append((program.name, runner))
            median = MEDIANS[(program.name, runner)]
            results[runner] = {"median": median, "min": median, "max": median}
        return results

    def snapshot(self):
        files = sorted(self.out.glob("*.json"))
        return (files[-1].name, json.loads(files[-1].read_text())) if files else None

    def run_compare(self, *args):
        argv = ["compare.py", "--sw", str(self.root / "stitchwort"), *args]
        with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(SystemExit) as caught:
                compare.main()
        return caught.exception

    def json_files(self):
        return sorted(self.out.glob("*.json"))

    def finished(self):
        files = self.json_files()
        self.assertEqual(len(files), 1, files)
        return files[0], json.loads(files[0].read_text())

    def write_partial(self, path, commit=COMMIT):
        data = {
            "meta": {"commit": commit, "host": "test-host", "versions": {}, "load": [], "builds": {"native:alpha": 1.5}},
            "partial": True,
            "timings": {
                "null": {"run": {"median": 0.1, "min": 0.1, "max": 0.1}},
                "alpha": {"run": {"median": 1.1, "min": 1.1, "max": 1.1}},
            },
        }
        path.write_text(json.dumps(data))
        return path

    def test_partial_written_after_each_program(self):
        self.assertEqual(self.run_compare("--runners", "run").code, 0)

        # Before alpha was timed, the file held only the finished null program.
        self.assertEqual([name for name, _ in self.shots], ["null", "alpha", "beta"])
        self.assertIsNone(self.shots[0][1], "no result before the first program finishes")
        name_at_alpha, at_alpha = self.shots[1][1]
        self.assertTrue(at_alpha["partial"])
        self.assertEqual(list(at_alpha["timings"]), ["null"])
        name_at_beta, at_beta = self.shots[2][1]
        self.assertTrue(at_beta["partial"])
        self.assertEqual(list(at_beta["timings"]), ["null", "alpha"])

        path, final = self.finished()
        self.assertEqual(name_at_alpha, path.name, "the stamp is chosen once, at the start")
        self.assertEqual(name_at_beta, path.name)
        self.assertNotIn("partial", final)
        self.assertEqual(list(final["timings"]), ["null", "alpha", "beta"])
        self.assertEqual(final["timings"]["alpha"]["run"]["median"], 1.1)
        self.assertTrue((self.out / (path.stem + ".md")).exists())
        self.assertEqual([p.name for p in self.out.iterdir() if p.name.endswith(".tmp")], [])

    def test_tables_show_styles_and_their_means(self):
        self.assertEqual(self.run_compare("--runners", "native,lean").code, 0)

        md = (self.out / (self.finished()[0].stem + ".md")).read_text()
        self.assertIn("| Program | style | native | lean |", md)
        self.assertIn("| beta | E/P mixed |", md)
        self.assertIn("| core | - | 4.00x (2 programs) |", md)
        self.assertIn("| core, like for like | - | 2.00x (1 programs) |", md)
        self.assertIn("| core P/P | 2.00x (1 programs) |", md)
        self.assertIn("Mixed, listed and in no style mean: beta (E/P).", md)

    def test_a_row_on_another_structure_is_in_no_mean(self):
        ratios = {"k": {"lean": 2.0}, "k-hash": {"lean": 8.0}, "k-array": {"lean": 8.0}}
        sets = dict.fromkeys(ratios, "general")
        styles = dict.fromkeys(ratios, "L/L")
        text = compare.geomean_lines(ratios, sets, styles)
        self.assertIn("| general | - | 2.00x (1 programs) |", text)
        self.assertIn("| general L/L | 2.00x (1 programs) |", text)

    def test_resume_keeps_timed_pairs(self):
        prior = self.write_partial(self.root / "prior.json")
        self.assertEqual(self.run_compare("--runners", "run", "--resume", str(prior)).code, 0)

        pairs, skip = self.checked[0]
        self.assertEqual(skip, {("null", "run"), ("alpha", "run")})
        self.assertIn(("beta", "run"), pairs)
        self.assertEqual(self.timed, [("beta", "run")])

        path, final = self.finished()
        self.assertNotIn("partial", final)
        self.assertEqual(final["timings"]["null"]["run"]["median"], 0.1)
        self.assertEqual(final["timings"]["alpha"]["run"]["median"], 1.1)
        self.assertEqual(final["timings"]["beta"]["run"]["median"], 2.1)
        self.assertEqual(final["meta"]["builds"]["native:alpha"], 1.5)
        self.assertTrue((self.out / (path.stem + ".md")).exists())

    def test_resume_refuses_another_commit(self):
        prior = self.write_partial(self.root / "prior.json", commit="deadbee")
        error = self.run_compare("--runners", "run", "--resume", str(prior))
        self.assertNotEqual(error.code, 0)
        self.assertIn("deadbee", str(error))
        self.assertIn("--resume-any-commit", str(error))
        self.assertEqual(self.timed, [])

        self.assertEqual(self.run_compare("--runners", "run", "--resume", str(prior), "--resume-any-commit").code, 0)
        self.assertEqual(self.timed, [("beta", "run")])

    def test_resume_refuses_a_finished_file(self):
        prior = self.root / "done.json"
        prior.write_text(json.dumps({"meta": {"commit": COMMIT}, "timings": {}}))
        error = self.run_compare("--resume", str(prior))
        self.assertIn("not a partial", str(error))
        self.assertEqual(self.timed, [])


if __name__ == "__main__":
    unittest.main()
