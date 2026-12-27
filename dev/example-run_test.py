#!/usr/bin/env python3
"""Tests of dev/example-run's reading of the compiler's output:
`python3 dev/example-run_test.py`. That it agrees with the example tests is
seen by running both on the same names."""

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


if __name__ == "__main__":
    unittest.main()
