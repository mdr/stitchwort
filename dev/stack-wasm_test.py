#!/usr/bin/env python3
"""Tests of the two modules that dev/stack-wasm measures:
`python3 dev/stack-wasm_test.py`."""

import importlib.machinery
import importlib.util
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
TOOL = Path(__file__).with_name("stack-wasm")
SHIPPED = "wasm-opt -Oz -ocimfs=30 --enable-bulk-memory \\\n  -o out.wasm in.wasm\n"


def load():
    loader = importlib.machinery.SourceFileLoader("stack_wasm", str(TOOL))
    spec = importlib.util.spec_from_loader("stack_wasm", loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


class Modules(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tool = load()
        self.tool.ROOT = folder.name
        os.mkdir(os.path.join(folder.name, "web"))
        Path(folder.name, "web", "build.sh").write_text(SHIPPED)

    def test_the_ordinary_module_has_the_shipped_flags(self):
        self.tool.use_module(False)
        flags = self.tool.wasm_opt_flags()
        self.assertEqual(flags[:3], ["-Oz", "-ocimfs=30", "--enable-bulk-memory"])
        self.assertIn("-g", flags)

    def test_the_other_inlines_nothing_and_gives_no_limit_twice(self):
        self.tool.use_module(True)
        flags = self.tool.wasm_opt_flags()
        self.assertNotIn("-ocimfs=30", flags)
        self.assertEqual(flags.count("-ocimfs=0"), 1)
        self.assertIn("--enable-bulk-memory", flags)

    def test_the_two_share_no_file(self):
        def files():
            return {self.tool.SITE, self.tool.CACHE, self.tool.FRAMES, self.tool.WASM}

        self.tool.use_module(False)
        shipped = files()
        self.tool.use_module(True)
        self.assertFalse(shipped & files())

    def test_the_repository_s_build_script_can_be_read(self):
        self.tool.ROOT = str(TOOL.parent.parent)
        self.tool.use_module(False)
        self.assertIn("-Oz", self.tool.wasm_opt_flags())


if __name__ == "__main__":
    unittest.main()
