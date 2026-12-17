#!/usr/bin/env python3
"""Tests for dev/lsp-probe.py's framing, positions and step parser.
Run: nix develop -c python3 dev/lsp_probe_test.py"""
import importlib.machinery
import importlib.util
import os
import unittest

here = os.path.dirname(os.path.abspath(__file__))


def load(filename):
    path = os.path.join(here, filename)
    loader = importlib.machinery.SourceFileLoader("lsp_probe", path)
    mod = importlib.util.module_from_spec(importlib.util.spec_from_loader("lsp_probe", loader))
    loader.exec_module(mod)
    return mod


lp = load("lsp-probe.py")


class Framing(unittest.TestCase):
    def test_round_trip(self):
        msg = {"jsonrpc": "2.0", "id": 1, "method": "hover", "params": {"text": "héllo"}}
        raw = lp.encode_message(msg)
        header, body = raw.split(b"\r\n\r\n", 1)
        self.assertEqual(header, b"Content-Length: %d" % len(body))
        parser = lp.FrameParser()
        self.assertEqual(parser.feed(raw), [msg])

    def test_byte_at_a_time_and_multiple_frames(self):
        a = {"jsonrpc": "2.0", "id": 1, "result": None}
        b = {"jsonrpc": "2.0", "method": "window/showMessage", "params": {"message": "hi"}}
        raw = lp.encode_message(a) + lp.encode_message(b)
        parser = lp.FrameParser()
        got = []
        for i in range(len(raw)):
            got.extend(parser.feed(raw[i:i + 1]))
        self.assertEqual(got, [a, b])

    def test_extra_headers(self):
        body = b'{"ok":true}'
        raw = b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n" \
              b"Content-Length: %d\r\n\r\n%s" % (len(body), body)
        self.assertEqual(lp.FrameParser().feed(raw), [{"ok": True}])

    def test_missing_content_length_is_refused(self):
        with self.assertRaises(ValueError):
            lp.FrameParser().feed(b"Content-Type: text/plain\r\n\r\n{}")


class Positions(unittest.TestCase):
    def test_one_based_to_lsp(self):
        self.assertEqual(lp.parse_position("10:5"), (10, 5))
        self.assertEqual(lp.lsp_position(10, 5), {"line": 9, "character": 4})
        self.assertEqual(lp.lsp_position(*lp.parse_position("1:1")), {"line": 0, "character": 0})
        self.assertEqual(lp.format_lsp_position({"line": 9, "character": 4}), "10:5")

    def test_bad_positions(self):
        for bad in ("10", "10:5:1", "0:1", "10:0", "-1:2", "a:b"):
            with self.assertRaises(ValueError, msg=bad):
                lp.parse_position(bad)

    def test_edit_replaces_range(self):
        text = "namespace Demo\n\ndef a: Nat := 1\n"
        # 1-based columns convert to 0-based offsets; end is exclusive.
        self.assertEqual(lp.apply_edit(text, "3:5-3:6=X"), "namespace Demo\n\ndef X: Nat := 1\n")
        self.assertEqual(lp.apply_edit(text, "3:5-3:6=a"), text)
        self.assertEqual(lp.apply_edit(text, "3:5-3:6=b"), "namespace Demo\n\ndef b: Nat := 1\n")

    def test_edit_multiline_and_zero_column(self):
        text = "one\ntwo\nthree\n"
        self.assertEqual(lp.apply_edit(text, "2:1-3:4=X"), "one\nXee\n")
        self.assertEqual(lp.apply_edit(text, "1:0-1:4=X"), "X\ntwo\nthree\n")
        self.assertEqual(lp.apply_edit(text, "1:2-2:3==a=b"), "o=a=bo\nthree\n")

    def test_edit_at_end_and_newline_text(self):
        self.assertEqual(lp.apply_edit("abc\n", "1:4-1:4=!"), "abc!\n")
        self.assertEqual(lp.apply_edit("abc", "1:99-1:99=!"), "abc!")
        with self.assertRaises(ValueError):
            lp.apply_edit("abc", "1:3-1:1=x")


class Steps(unittest.TestCase):
    def test_steps_keep_command_line_order(self):
        opts = lp.parse_args([
            "Foo.sw", "--open", "--wait-diagnostics", "--hover", "10:5",
            "--completion", "11:8", "--definition", "3:4",
            "--request", "stitchwort/contextAt", '{"line":10,"character":5}',
            "--edit", "10:0-10:3=foo", "--wait-diagnostics", "--repeat", "2",
        ])
        self.assertEqual(opts.file, "Foo.sw")
        self.assertEqual(opts.repeat, 2)
        self.assertEqual(opts.steps, [
            ("open",),
            ("wait-diagnostics",),
            ("hover", "10:5"),
            ("completion", "11:8"),
            ("definition", "3:4"),
            ("request", "stitchwort/contextAt", '{"line":10,"character":5}'),
            ("edit", "10:0-10:3=foo"),
            ("wait-diagnostics",),
        ])

    def test_defaults_and_empty_steps(self):
        opts = lp.parse_args(["Foo.sw"])
        self.assertEqual(opts.steps, [])
        self.assertEqual(opts.repeat, 1)
        self.assertEqual(opts.timeout, 60.0)
        self.assertIsNone(opts.root)
        self.assertFalse(opts.json)
        self.assertFalse(opts.verbose)

    def test_server_command(self):
        self.assertEqual(lp.server_command("./target/release/stitchwort lsp"),
                         ["./target/release/stitchwort", "lsp"])
        self.assertEqual(lp.server_command("/tmp/stitchwort"), ["/tmp/stitchwort", "lsp"])
        self.assertEqual(lp.server_command("/tmp/my-lsp --flag"), ["/tmp/my-lsp", "--flag"])


if __name__ == "__main__":
    unittest.main()
