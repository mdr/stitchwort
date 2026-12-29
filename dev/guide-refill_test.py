#!/usr/bin/env python3
"""Tests for dev/guide-refill. Run: python3 dev/guide-refill_test.py"""
import importlib.machinery
import importlib.util
import os
import tempfile
import unittest

here = os.path.dirname(os.path.abspath(__file__))
loader = importlib.machinery.SourceFileLoader("refill", os.path.join(here, "guide-refill"))
tool = importlib.util.module_from_spec(importlib.util.spec_from_loader("refill", loader))
loader.exec_module(tool)

EXAMPLE = """-- begin a
export abstract def one: Nat :=
  1

  -- its last line

-- end a
def oneMore: Nat := 2
"""

PAGE = """Words.  \x0c
<!-- snippet: x.sw@one -->
```stitchwort
stale
```
<!-- output: check x.sw -->
```text
right   

```
<!-- snippet: x.sw#b -->
```stitchwort
kept
```
<!-- snippet: x.sw -->
Words, no block.
No line feed at the end"""


class Refill(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        with open(os.path.join(folder.name, "x.sw"), "w", encoding="utf-8") as f:
            f.write(EXAMPLE)
        self.addCleanup(setattr, tool, "EXAMPLES", tool.EXAMPLES)
        tool.EXAMPLES = folder.name

    def expected(self, kind, spec):
        return tool.snippet(spec) if kind == "snippet" else "right\n"

    def test_a_snippet_is_a_file_a_region_or_declarations(self):
        one = "export abstract def one: Nat :=\n  1\n\n  -- its last line"
        self.assertEqual(tool.snippet("x.sw@one"), one)
        self.assertEqual(tool.snippet("x.sw@oneMore, one"), f"def oneMore: Nat := 2\n\n{one}")
        self.assertEqual(tool.snippet("x.sw#a"), one + "\n")
        self.assertEqual(tool.snippet("x.sw"), one + "\n\ndef oneMore: Nat := 2")
        for missing in ("y.sw", "x.sw#b", "x.sw@on"):
            with self.assertRaises(tool.Unmatched):
                tool.snippet(missing)

    def test_only_a_block_that_differs_changes(self):
        new, blocks, changed, problems = tool.refill("p.md", PAGE, self.expected)
        self.assertEqual(new, PAGE.replace("stale", tool.snippet("x.sw@one")))
        self.assertEqual((blocks, changed), (4, 1))
        self.assertEqual([p.split(": `")[0] for p in problems], ["p.md:11", "p.md:15"])
        again = tool.refill("p.md", new, self.expected)
        self.assertEqual((again[0], again[2]), (new, 0))

    def test_only_the_note_about_the_check_cache_goes_unquoted(self):
        audited = "audited 1 theorem\n"
        start = "note: taken from the check cache, not checked again: "
        end = ". `--no-cache` checks everything"
        files = "75 of 112 library files and namespaces"
        others = (", and 1 declaration of the others", ", and 20 declarations of the others")
        for what in ("", *others):
            self.assertEqual(tool.CACHE_NOTE.sub("", f"{audited}{start}{files}{what}{end}\n"), audited)
        for line in (
            "note: a new note",
            start + files,
            f"{start}{files}{end}. And more",
            f"{start}{files}, and 2 theorems{end}",
            f"{start}some of 112 library files and namespaces{end}",
            f"  {start}{files}{end}",
        ):
            printed = f"{audited}{line}\n"
            self.assertEqual(tool.CACHE_NOTE.sub("", printed), printed)


if __name__ == "__main__":
    unittest.main()
