#!/usr/bin/env python3
"""Reproduce and time Stitchwort editor behaviour without a GUI (SW-5106).

Starts the language server over stdio, opens a file, and runs a sequence of
steps given on the command line. Each step prints one line with its name,
elapsed time in seconds, and a short summary; --json prints one JSON object
per step (with the full result) instead.

    nix develop -c python3 dev/lsp-probe.py FILE \\
        --open --wait-diagnostics --hover 10:5 --completion 11:8 \\
        --definition 3:4 --edit '10:1-10:3=foo' --wait-diagnostics --repeat 2

Positions are 1-based line:column as the editor shows them (converted to
LSP's 0-based positions); an edit range replaces the text start..end
(end exclusive after the conversion) with the text after `=`. A cold std
takes around 10 s before the first diagnostics, so --wait-diagnostics waits
up to --timeout (default 60 s).

Options:

    --server CMD       server command (default: ./target/release/stitchwort lsp;
                       a bare stitchwort binary gets `lsp` appended)
    --root DIR         workspace/root folder (default: the file's folder)
    --timeout SECONDS  per-step request/wait timeout (default 60)
    --repeat N         run the step sequence N times (default 1)
    --verbose          print server notifications of interest
                       (window/showMessage, $/progress) as they arrive
    --json             print full step results as JSON lines

Steps:

    --open                    textDocument/didOpen FILE
    --wait-diagnostics        wait for publishDiagnostics of the current version
    --hover LINE:COL          textDocument/hover
    --completion LINE:COL     textDocument/completion
    --definition LINE:COL     textDocument/definition
    --request METHOD JSON     any LSP request, e.g. stitchwort/contextAt with
                              '{"line":10,"character":5}' (top-level 1-based
                              line/character become the open file's position)
    --edit START-END=TEXT     edit LINE:COL-LINE:COL (sends full didChange)

The server's requests to the client (workspace/configuration,
window/workDoneProgress/create, client/registerCapability,
window/showMessageRequest and others) are answered with null/empty results.
"""
import argparse
import json
import os
import re
import select
import shlex
import subprocess
import sys
import time
from pathlib import Path
from urllib.parse import unquote, urlparse

DEFAULT_SERVER = "./target/release/stitchwort lsp"
JSON_RPC = "2.0"


# ---- framing ---------------------------------------------------------------

def encode_message(message):
    """One JSON-RPC message in LSP's Content-Length framed form."""
    body = json.dumps(message, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


class FrameParser:
    """Incremental parser for Content-Length framed JSON messages."""

    def __init__(self):
        self.buffer = bytearray()

    def feed(self, data):
        self.buffer.extend(data)
        messages = []
        while True:
            sep = self.buffer.find(b"\r\n\r\n")
            if sep < 0:
                break
            header = bytes(self.buffer[:sep]).decode("ascii", "replace")
            length = None
            for line in header.split("\r\n"):
                name, _, value = line.partition(":")
                if name.strip().lower() == "content-length":
                    length = int(value.strip())
            if length is None:
                raise ValueError(f"message without Content-Length: {header!r}")
            start = sep + 4
            if len(self.buffer) < start + length:
                break
            body = bytes(self.buffer[start:start + length])
            del self.buffer[:start + length]
            messages.append(json.loads(body.decode("utf-8")))
        return messages


# ---- positions and edits ---------------------------------------------------

def parse_position(text):
    """Parse a 1-based `line:column` string into (line, column)."""
    m = re.fullmatch(r"\s*(\d+):(\d+)\s*", text)
    if not m:
        raise ValueError(f"expected LINE:COL, got {text!r}")
    line, column = int(m.group(1)), int(m.group(2))
    if line < 1 or column < 1:
        raise ValueError(f"positions are 1-based: {text!r}")
    return line, column


def lsp_position(line, column):
    """Convert a 1-based (line, column) to an LSP Position."""
    return {"line": line - 1, "character": max(0, column - 1)}


def format_lsp_position(pos):
    """Convert an LSP Position back to 1-based `line:column`."""
    return f"{pos['line'] + 1}:{pos['character'] + 1}"


def parse_edit_spec(spec):
    """Parse `LINE:COL-LINE:COL=TEXT` into (line1, col1, line2, col2, text)."""
    m = re.fullmatch(r"(\d+):(-?\d+)-(\d+):(-?\d+)=(.*)", spec, re.S)
    if not m:
        raise ValueError(f"expected LINE:COL-LINE:COL=TEXT, got {spec!r}")
    line1, col1, line2, col2 = (int(m.group(i)) for i in range(1, 5))
    if line1 < 1 or line2 < 1:
        raise ValueError(f"lines are 1-based in {spec!r}")
    if col1 < 0 or col2 < 0:
        raise ValueError(f"columns are 1-based (0 allowed as line start) in {spec!r}")
    return line1, col1, line2, col2, m.group(5)


def _line_starts(text):
    starts = [0]
    for i, ch in enumerate(text):
        if ch == "\n":
            starts.append(i + 1)
    return starts


def offset_of(text, line, column):
    """1-based (line, column) to a character offset in text.

    Column 0 is treated as the start of the line, and a column past the
    line's end stops at the end of its text (before the newline).
    """
    starts = _line_starts(text)
    if line - 1 >= len(starts):
        return len(text)
    start = starts[line - 1]
    if line < len(starts):
        next_start = starts[line]
        nl = 2 if text[next_start - 2:next_start] == "\r\n" else 1
        end = max(start, next_start - nl)
    else:
        end = len(text)
    return min(start + max(0, column - 1), end)


def apply_edit(text, spec):
    """Apply a `LINE:COL-LINE:COL=TEXT` edit to text and return the new text."""
    line1, col1, line2, col2, replacement = parse_edit_spec(spec)
    start = offset_of(text, line1, col1)
    end = offset_of(text, line2, col2)
    if end < start:
        raise ValueError(f"edit range ends before it starts: {spec!r}")
    return text[:start] + replacement + text[end:]


# ---- CLI steps -------------------------------------------------------------

class _StepAction(argparse.Action):
    """Append the option itself, in command-line order, to opts.steps."""

    def __call__(self, parser, namespace, values, option_string=None):
        if namespace.steps is None:
            namespace.steps = []
        kind = option_string.lstrip("-")
        if values is None or values == []:
            args = ()
        elif isinstance(values, (list, tuple)):
            args = tuple(values)
        else:
            args = (values,)
        namespace.steps.append((kind, *args))


def build_parser():
    ap = argparse.ArgumentParser(
        prog="lsp-probe.py",
        description="Small stdio LSP client for reproducing and timing editor behaviour.",
    )
    ap.add_argument("file", help="the source file to open")
    ap.add_argument("--server", default=DEFAULT_SERVER, help="server command (default: %(default)s)")
    ap.add_argument("--root", default=None, help="workspace folder (default: the file's folder)")
    ap.add_argument("--timeout", type=float, default=60.0, help="seconds per step (default: %(default)s)")
    ap.add_argument("--repeat", type=int, default=1, help="repeat the steps N times (default: 1)")
    ap.add_argument("--verbose", action="store_true", help="print server notifications of interest")
    ap.add_argument("--json", action="store_true", help="print full results as JSON lines")
    ap.set_defaults(steps=None)
    ap.add_argument("--open", nargs=0, action=_StepAction, help="open the file")
    ap.add_argument("--wait-diagnostics", nargs=0, action=_StepAction,
                    help="wait for diagnostics of the current version")
    ap.add_argument("--hover", metavar="LINE:COL", action=_StepAction, help="hover request")
    ap.add_argument("--completion", metavar="LINE:COL", action=_StepAction, help="completion request")
    ap.add_argument("--definition", metavar="LINE:COL", action=_StepAction, help="definition request")
    ap.add_argument("--request", metavar=("METHOD", "JSON"), nargs=2, action=_StepAction,
                    help="a raw request method and JSON params")
    ap.add_argument("--edit", metavar="START-END=TEXT", action=_StepAction,
                    help="edit the open text and send didChange")
    return ap


def parse_args(argv=None):
    opts = build_parser().parse_args(argv)
    if opts.steps is None:
        opts.steps = []
    if opts.repeat < 1:
        raise ValueError("--repeat must be at least 1")
    return opts


def server_command(server):
    parts = shlex.split(server)
    if not parts:
        raise ValueError("empty --server command")
    if len(parts) == 1 and Path(parts[0]).name == "stitchwort":
        parts.append("lsp")
    return parts


# ---- client ----------------------------------------------------------------

class LspError(Exception):
    """An error response from the server."""


class LspTimeout(Exception):
    """A request or notification wait timed out."""


class LspClient:
    def __init__(self, argv, verbose=False):
        self.proc = subprocess.Popen(
            argv,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=None,
            bufsize=0,
        )
        self.in_fd = self.proc.stdin.fileno()
        self.out_fd = self.proc.stdout.fileno()
        self.parser = FrameParser()
        self.next_id = 1
        self.responses = {}
        self.notifications = []
        self.verbose = verbose
        self.diagnostics = {}   # uri -> {"diagnostics", "version", "seq", "time"}
        self.diag_seq = 0
        self.alive = True

    def send(self, message):
        data = encode_message(message)
        view = memoryview(data)
        while view:
            n = os.write(self.in_fd, view)
            view = view[n:]

    def notify(self, method, params=None):
        self.send({"jsonrpc": JSON_RPC, "method": method, "params": params})

    def request(self, method, params, deadline):
        rid = self.next_id
        self.next_id += 1
        self.send({"jsonrpc": JSON_RPC, "id": rid, "method": method, "params": params})
        self.pump_until(lambda: rid in self.responses, deadline, f"{method} response")
        response = self.responses.pop(rid)
        if "error" in response and response["error"] is not None:
            error = response["error"]
            raise LspError(error.get("message", json.dumps(error)) if isinstance(error, dict) else str(error))
        return response.get("result")

    def pump_until(self, predicate, deadline, what):
        if predicate():
            return
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise LspTimeout(f"timed out waiting for {what}")
            ready, _, _ = select.select([self.out_fd], [], [], remaining)
            if not ready:
                raise LspTimeout(f"timed out waiting for {what}")
            try:
                data = os.read(self.out_fd, 65536)
            except OSError as e:
                raise EOFError(f"language server closed its output: {e}") from e
            if not data:
                raise EOFError("language server closed its output")
            for message in self.parser.feed(data):
                self._dispatch(message)
            if predicate():
                return

    def _dispatch(self, message):
        if "method" in message and "id" in message:
            self._answer_server_request(message)
        elif "method" in message:
            self._handle_notification(message)
        elif "id" in message:
            self.responses[message["id"]] = message

    def _answer_server_request(self, message):
        method = message["method"]
        if self.verbose:
            print(f"[server] request {method}", file=sys.stderr)
        params = message.get("params")
        if method == "workspace/configuration":
            items = (params or {}).get("items") or []
            result = [None] * len(items)
        elif method == "workspace/applyEdit":
            result = {"applied": False}
        elif method == "window/showMessageRequest":
            result = None
        else:
            result = None
        self.send({"jsonrpc": JSON_RPC, "id": message["id"], "result": result})

    def _handle_notification(self, message):
        method = message["method"]
        params = message.get("params") or {}
        if method == "textDocument/publishDiagnostics":
            self.diag_seq += 1
            self.diagnostics[params.get("uri")] = {
                "diagnostics": params.get("diagnostics") or [],
                "version": params.get("version"),
                "seq": self.diag_seq,
                "time": time.monotonic(),
            }
            return
        self.notifications.append(message)
        if not self.verbose:
            return
        if method == "window/showMessage":
            print(f"[server] window/showMessage: {params.get('message', '')}", file=sys.stderr)
        elif method == "$/progress":
            value = params.get("value", params)
            if isinstance(value, dict):
                bits = [str(value.get(k)) for k in ("kind", "title", "message") if value.get(k)]
                if value.get("percentage") is not None:
                    bits.append(f"{value['percentage']}%")
                text = " ".join(bits) or json.dumps(value, ensure_ascii=False)[:200]
            else:
                text = str(value)[:200]
            print(f"[server] $/progress: {text}", file=sys.stderr)

    def kill(self):
        if self.proc.poll() is None:
            try:
                self.proc.kill()
            except ProcessLookupError:
                pass
            try:
                self.proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
        self.alive = False

    def close(self, initialized):
        if self.proc.poll() is None and initialized and self.alive:
            try:
                deadline = time.monotonic() + 5
                self.request("shutdown", None, deadline)
                self.notify("exit", None)
            except Exception:
                pass
            try:
                self.proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
        if self.proc.poll() is None:
            self.kill()
        self.alive = False
        for stream in (self.proc.stdin, self.proc.stdout):
            try:
                if stream:
                    stream.close()
            except OSError:
                pass


# ---- summaries -------------------------------------------------------------

def _hover_text(result):
    if result is None:
        return ""
    contents = result.get("contents") if isinstance(result, dict) else result
    if isinstance(contents, str):
        return contents
    if isinstance(contents, dict):
        return str(contents.get("value", "") or contents.get("text", ""))
    if isinstance(contents, list):
        parts = []
        for item in contents:
            if isinstance(item, str):
                parts.append(item)
            elif isinstance(item, dict):
                parts.append(str(item.get("value", "") or ""))
        return "\n".join(parts)
    return ""


def _completion_count(result):
    if result is None:
        return 0
    if isinstance(result, list):
        return len(result)
    if isinstance(result, dict):
        items = result.get("items")
        return len(items) if isinstance(items, list) else 0
    return 0


def _uri_name(uri):
    if uri.startswith("file://"):
        path = unquote(urlparse(uri).path)
        return os.path.basename(path)
    return uri


def _location_summary(result):
    if result is None:
        return "none"
    locs = result if isinstance(result, list) else [result]
    if not locs:
        return "none"

    def one(loc):
        if not isinstance(loc, dict):
            return str(loc)[:80]
        if "targetUri" in loc:
            uri = loc["targetUri"]
            rng = loc.get("targetSelectionRange") or loc.get("targetRange") or {}
        else:
            uri = loc.get("uri", "?")
            rng = loc.get("range") or {}
        start = rng.get("start", {})
        pos = f"{start.get('line', 0) + 1}:{start.get('character', 0) + 1}"
        return f"{_uri_name(uri)}:{pos}"

    first = one(locs[0])
    if len(locs) == 1:
        return first
    return f"{first} (+{len(locs) - 1} more)"


def _diagnostics_summary(diagnostics):
    if not diagnostics:
        return "0 diagnostics"
    parts = []
    for d in diagnostics[:3]:
        code = d.get("code")
        msg = " ".join(str(d.get("message", "")).split())
        if len(msg) > 120:
            msg = msg[:117] + "..."
        parts.append(f"{code} {msg}" if code else msg)
    more = f" (+{len(diagnostics) - len(parts)} more)" if len(diagnostics) > len(parts) else ""
    return f"{len(diagnostics)} diagnostics: " + "; ".join(parts) + more


# ---- probe -----------------------------------------------------------------

class Probe:
    def __init__(self, opts):
        self.opts = opts
        self.file = Path(opts.file).resolve()
        self.root = Path(opts.root).resolve() if opts.root else self.file.parent
        self.uri = self.file.as_uri()
        self.text = None
        self.version = 0
        self.opened = False
        self.client = None

    def start(self):
        self.client = LspClient(server_command(self.opts.server), verbose=self.opts.verbose)
        root_uri = self.root.as_uri()
        capabilities = {
            "workspace": {
                "workspaceFolders": True,
                "configuration": True,
                "applyEdit": True,
                "workspaceEdit": {"documentChanges": True},
                "didChangeConfiguration": {"dynamicRegistration": False},
                "semanticTokens": {"refreshSupport": False},
                "inlayHint": {"refreshSupport": False},
                "codeLens": {"refreshSupport": False},
            },
            "window": {
                "workDoneProgress": True,
                "showMessage": {"messageActionItem": {"additionalPropertiesSupport": True}},
            },
            "textDocument": {
                "synchronization": {"didSave": True},
                "publishDiagnostics": {"versionSupport": True},
                "hover": {"contentFormat": ["markdown", "plaintext"]},
                "completion": {"completionItem": {"snippetSupport": False}},
                "definition": {"linkSupport": True},
            },
        }
        params = {
            "processId": os.getpid(),
            "clientInfo": {"name": "stitchwort-lsp-probe", "version": "1"},
            "rootUri": root_uri,
            "rootPath": str(self.root),
            "workspaceFolders": [{"uri": root_uri, "name": self.root.name or "/"}],
            "capabilities": capabilities,
        }
        deadline = time.monotonic() + self.opts.timeout
        self.client.request("initialize", params, deadline)
        self.client.notify("initialized", {})
        self.initialized = True

    def run_steps(self):
        for _ in range(self.opts.repeat):
            for step in self.opts.steps:
                label, seconds, summary, result, failed = self.do_step(step)
                if self.opts.json:
                    print(json.dumps({
                        "step": label,
                        "seconds": round(seconds, 6),
                        "summary": summary,
                        "result": result,
                    }, ensure_ascii=False))
                else:
                    print(f"{label}  {seconds:.3f}s  {summary}")
                sys.stdout.flush()
                if failed:
                    return 1
        return 0

    def do_step(self, step):
        started = time.perf_counter()
        kind = step[0]
        if kind == "request":
            label = f"request {step[1]}"
        elif len(step) == 1:
            label = kind
        else:
            label = f"{kind} {' '.join(step[1:])}"
        deadline = time.monotonic() + self.opts.timeout
        failed = False
        try:
            if kind == "open":
                result, summary = self.step_open()
            elif kind == "wait-diagnostics":
                result, summary = self.step_wait_diagnostics(deadline)
            elif kind == "hover":
                result, summary = self.step_hover(step[1], deadline)
            elif kind == "completion":
                result, summary = self.step_completion(step[1], deadline)
            elif kind == "definition":
                result, summary = self.step_definition(step[1], deadline)
            elif kind == "request":
                result, summary = self.step_request(step[1], step[2], deadline)
            elif kind == "edit":
                result, summary = self.step_edit(step[1])
            else:
                raise ValueError(f"unknown step {kind}")
        except LspError as e:
            result, summary, failed = {"error": str(e)}, f"error: {e}", True
        except ValueError as e:
            result, summary, failed = {"error": str(e)}, f"error: {e}", True
        return label, time.perf_counter() - started, summary, result, failed

    def step_open(self):
        if self.opened:
            return {"version": self.version}, f"already open (v{self.version})"
        self.text = self.file.read_text(encoding="utf-8")
        self.version = 1
        self.client.notify("textDocument/didOpen", {
            "textDocument": {
                "uri": self.uri,
                "languageId": "stitchwort",
                "version": self.version,
                "text": self.text,
            }
        })
        self.opened = True
        lines = len(self.text.splitlines())
        return {"version": self.version}, f"{self.file.name} v{self.version} ({lines} lines)"

    def _need_open(self):
        if not self.opened:
            raise ValueError("the file is not open: add --open first")

    def step_wait_diagnostics(self, deadline):
        self._need_open()
        start_seq = self.client.diag_seq

        def ready():
            record = self.client.diagnostics.get(self.uri)
            if record is None:
                return False
            version = record["version"]
            if version is not None:
                return version >= self.version
            return record["seq"] > start_seq

        self.client.pump_until(ready, deadline, "diagnostics")
        record = self.client.diagnostics[self.uri]
        diagnostics = record["diagnostics"]
        return diagnostics, _diagnostics_summary(diagnostics)

    def _position(self, spec):
        self._need_open()
        line, column = parse_position(spec)
        return lsp_position(line, column)

    def step_hover(self, spec, deadline):
        position = self._position(spec)
        result = self.client.request("textDocument/hover", {
            "textDocument": {"uri": self.uri},
            "position": position,
        }, deadline)
        text = _hover_text(result).strip()
        if not text:
            summary = "none"
        else:
            lines = [line.strip() for line in text.splitlines() if line.strip()]
            body = [line for line in lines if not line.startswith("```")]
            summary = (body[0] if body else lines[0])[:200]
        return result, summary

    def step_completion(self, spec, deadline):
        position = self._position(spec)
        result = self.client.request("textDocument/completion", {
            "textDocument": {"uri": self.uri},
            "position": position,
        }, deadline)
        count = _completion_count(result)
        return result, f"{count} items"

    def step_definition(self, spec, deadline):
        position = self._position(spec)
        result = self.client.request("textDocument/definition", {
            "textDocument": {"uri": self.uri},
            "position": position,
        }, deadline)
        return result, _location_summary(result)

    def step_request(self, method, raw_params, deadline):
        self._need_open()
        try:
            params = json.loads(raw_params)
        except json.JSONDecodeError as e:
            raise ValueError(f"invalid JSON params for {method}: {e}") from e
        if isinstance(params, dict) and "line" in params and "character" in params \
                and "textDocument" not in params:
            line = params.pop("line")
            character = params.pop("character")
            if not isinstance(line, int) or not isinstance(character, int):
                raise ValueError(f"line and character must be numbers in {raw_params!r}")
            parsed_line, parsed_column = parse_position(f"{line}:{character}")
            position = lsp_position(parsed_line, parsed_column)
            params = {"textDocument": {"uri": self.uri}, "position": position, **params}
        result = self.client.request(method, params, deadline)
        summary = json.dumps(result, ensure_ascii=False, separators=(",", ":"))
        if len(summary) > 400:
            summary = summary[:397] + "..."
        return result, summary

    def step_edit(self, spec):
        self._need_open()
        new_text = apply_edit(self.text, spec)
        self.text = new_text
        self.version += 1
        self.client.notify("textDocument/didChange", {
            "textDocument": {"uri": self.uri, "version": self.version},
            "contentChanges": [{"text": self.text}],
        })
        return {"version": self.version}, f"v{self.version} ({len(self.text)} chars)"


def main(argv=None):
    try:
        opts = parse_args(argv)
    except ValueError as e:
        print(f"lsp-probe: {e}", file=sys.stderr)
        return 2
    if not Path(opts.file).is_file():
        print(f"lsp-probe: no such file: {opts.file}", file=sys.stderr)
        return 2
    if not opts.steps:
        print("lsp-probe: no steps given (try --open --wait-diagnostics)", file=sys.stderr)
        return 2
    probe = Probe(opts)
    probe.initialized = False
    status = 0
    try:
        probe.start()
        status = probe.run_steps()
    except LspTimeout as e:
        print(f"lsp-probe: {e}", file=sys.stderr)
        if probe.client is not None:
            probe.client.kill()
        status = 1
    except (EOFError, BrokenPipeError, OSError, ValueError) as e:
        print(f"lsp-probe: {e}", file=sys.stderr)
        if probe.client is not None:
            probe.client.kill()
        status = 1
    finally:
        if probe.client is not None:
            probe.client.close(probe.initialized)
    return status


if __name__ == "__main__":
    sys.exit(main())
