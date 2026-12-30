#!/usr/bin/env python3
"""Tests of dev/example-run's reading of the compiler's output:
`python3 dev/example-run_test.py`. That it agrees with the example tests is
seen by running both on the same names."""

import contextlib
import io
import os
import tempfile
import unittest
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
from pathlib import Path

LOADER = SourceFileLoader("example_run", str(Path(__file__).with_name("example-run")))
RUN = module_from_spec(spec_from_loader("example_run", LOADER))
LOADER.exec_module(RUN)

ERROR = """[E-X] Error: no
   ╭─[ reject/a.sw:1:1 ]
   │
 1 │ ?0 + 100%b
───╯
"""


class ExampleRun(unittest.TestCase):
    def test_the_summary_is_cut_off_and_nothing_else(self):
        summary = (
            "1 error: in `a`\n"
            "2 declarations can't be checked until an error is fixed:\n"
            "  b  needs `a`\n"
            "  c  needs `a`\n"
            "lints: not counted, the check stopped at the errors above\n"
        )
        output, rest = RUN.split_summary(ERROR + summary)
        self.assertEqual(output, ERROR)
        self.assertEqual("".join(rest), summary)

    def test_a_line_that_is_no_summary_stays_in_the_output(self):
        text = "checked a.sw\nthread panicked\n"
        self.assertEqual(RUN.split_summary(text), (text, []))

    def test_notes_of_a_long_check_are_left_out(self):
        slow = (
            "note: still checking `Main.f`, for 7 s so far: one way of checking it failed, "
            "and others are being tried (stop the check to see its error)\n"
        )
        early = (
            "note: found an error at a.sw:1:1 (E-X: no); still checking, the full report "
            "comes at the end\n"
        )
        summary = "1 error: in `a`\n"
        said = slow + ERROR + early + summary
        self.assertEqual(RUN.split_summary(said), (ERROR, [summary]))

    def test_other_notes_stay_in_the_output(self):
        text = "note: found nothing\n  still checking is written here\n"
        self.assertEqual(RUN.split_summary(text), (text, []))

    def test_only_library_excerpts_lose_their_line_numbers(self):
        text = "\n".join([
            "    ╭─[ reject/a.sw:12:3 ]",
            " 12 │ x",
            "    ├─[ std/List/Toolkit.sw:996:7 ]",
            "    │",
            "996 │ y",
            "────╯",
            " 12 │ z",
        ])
        masked = text.replace("sw:996:7", "sw:_:_").replace("996 │", "  _ │")
        self.assertEqual(RUN.mask_std_lines(text), masked)

    def test_unknowns_and_made_names_are_refused_in_messages_only(self):
        RUN.refuse_unprintable(ERROR, names=True)
        with self.assertRaises(RUN.Wrong):
            RUN.refuse_unprintable(ERROR + "expected `?0 n`\n", names=True)
        made = ERROR.replace("100%b", "half.%step")
        with self.assertRaises(RUN.Wrong):
            RUN.refuse_unprintable(made, names=True)
        RUN.refuse_unprintable(made, names=False)

    def compiler(self, script, limits):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        path = Path(folder.name) / "stitchwort"
        path.write_text(f"#!/bin/sh\n{script}\n")
        os.chmod(path, 0o755)
        return RUN.Compiler(path, Path(folder.name), limits)

    def test_a_kind_is_every_example_of_it_or_those_named(self):
        everything, unknown = RUN.matching("", ["goals"])
        self.assertEqual({e.kind for e in everything}, {"goals"})
        self.assertGreater(len(everything), 1)
        name = everything[0].path.name
        self.assertIn(name, [e.path.name for e in RUN.matching(name, ["goals"])[0]])
        self.assertEqual(RUN.matching(name, ["soundness"]), ([], [name]))
        self.assertEqual(RUN.matching(""), ([], []))

    def test_an_exact_name_is_the_whole_one_with_or_without_its_ending(self):
        # `abilities-edge` has it in its name.
        name = "abilities"
        self.assertGreater(len(RUN.matching(name)[0]), 1)
        for named in (name, f"{name}.sw"):
            chosen, unknown = RUN.matching(named, exact=True)
            self.assertEqual(({e.path.stem for e in chosen}, unknown), ({name}, []))
        self.assertEqual(RUN.matching(name[:-1], exact=True), ([], [name[:-1]]))
        said = io.StringIO()
        with contextlib.redirect_stderr(said):
            RUN.verdict(1, 1, ["gone"], exact=True)
        self.assertIn("no example is named `gone`", said.getvalue())

    def test_what_the_cap_prints_is_no_output_of_the_compiler(self):
        [example, *_], _ = RUN.matching("", ["reject"])
        compiler = self.compiler("printf 'said\\n' >&2; exit 3", (500, 20))
        ran = compiler.run(example, "lint")
        self.assertEqual((ran.returncode, ran.stderr), (3, "said\n"))
        self.assertEqual([took[2] for took in compiler.took], [f"{example.name} (lint)"])

    def test_past_a_limit_the_example_is_stopped_and_the_limit_named(self):
        [example, *_], _ = RUN.matching("", ["reject"])
        with self.assertRaisesRegex(RUN.Stopped, r"`lint` was stopped, over the time limit: \d+ s, limit 1 s"):
            self.compiler("sleep 30", (500, 1)).run(example, "lint")

    def test_a_stopped_example_is_run_again_after_the_others(self):
        examples = RUN.matching("", ["goals"])[0][:3]
        order = []

        def run(_compiler, example, _update):
            order.append(example)
            if example is examples[2] or order.count(example) == 1 and example is examples[0]:
                raise RUN.Stopped("over")
            return True, "ok"

        real, RUN.run = RUN.run, run
        self.addCleanup(setattr, RUN, "run", real)
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            self.assertEqual(RUN.run_all(None, examples, False, 1, quiet=True), 2)
        self.assertEqual(order, [*examples, examples[0], examples[2]])
        self.assertEqual(printed.getvalue(), f"{examples[2].name}: over\n")

    def test_a_name_that_matches_nothing_fails_a_run_whose_examples_are_right(self):
        def verdict(*of):
            said = io.StringIO()
            with contextlib.redirect_stderr(said):
                return RUN.verdict(*of), said.getvalue()

        self.assertEqual(verdict(2, 2, []), (0, ""))
        self.assertEqual(verdict(1, 2, []), (1, ""))
        code, said = verdict(2, 2, ["gone", "lost"])
        self.assertEqual(code, 2)
        self.assertIn("contains `gone`, `lost` (the only thing wrong)", said)
        self.assertEqual(verdict(1, 2, ["gone"])[0], 1)
        self.assertEqual(verdict(0, 0, ["gone"])[0], 2)

    def test_a_header_with_several_codes_is_told_to_have_one(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "two.sw"
            for codes in ["E-ONE, E-TWO", "E-ONE E-TWO"]:
                path.write_text(f"-- expect-error: {codes}\ndef x: Nat := 1\n")
                with self.assertRaisesRegex(RUN.Wrong, "names several codes, and only one is allowed"):
                    RUN.rejected(None, RUN.Example("reject", path))
            path.write_text("-- expect-error: E-ONE\n")
            self.assertEqual(RUN.Example("reject", path).expected("expect-error"), "E-ONE")

    def test_a_compiler_that_lacks_only_the_manual_s_changes_is_used(self):
        # As rustc lists a file read with `include_str!`.
        with tempfile.TemporaryDirectory() as folder:
            info = Path(folder) / "x.d"
            info.write_text("crates/syntax/src/parser/../../../../docs/syntax.md:\n")
            self.assertEqual(RUN.built.listed(info), {RUN.built.ROOT / "docs/syntax.md"})
        code, said = RUN.built.code_only(["docs/syntax.md", "docs/testing.md"])
        self.assertEqual(code, [])
        self.assertIn("only the manual changed since it was built (docs/syntax.md, docs/testing.md)", said)
        both = ["crates/elab/src/lib.rs", "docs/syntax.md"]
        self.assertEqual(RUN.built.code_only(both), (both[:1], None))
        self.assertEqual(RUN.built.code_only([]), ([], None))


if __name__ == "__main__":
    unittest.main()
