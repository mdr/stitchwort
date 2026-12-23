'use strict';
// The "Run" lens above `main`: the command registered by runs.js, against a
// stub `vscode`, with the terminal it asks for then run for real on a stub CLI.
const test = require('node:test');
const assert = require('node:assert');
const cp = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const Module = require('node:module');

const commands = new Map();
let terminal;
let picked;
let dialog;
const nothing = () => ({ dispose() {} });
const vscode = {
  Uri: { parse: (p) => ({ fsPath: p, toString: () => p }), file: (p) => ({ fsPath: p, toString: () => p }) },
  TestRunProfileKind: { Run: 1 },
  window: {
    createOutputChannel: nothing,
    createTerminal: (options) => {
      terminal = options;
      return { show() {}, dispose() {} };
    },
    showOpenDialog: async (options) => {
      dialog = options;
      return picked && [vscode.Uri.file(picked)];
    },
    showErrorMessage: (message) => assert.fail(message),
  },
  languages: { createDiagnosticCollection: () => ({ delete() {}, dispose() {} }) },
  commands: { registerCommand: (name, fn) => (commands.set(name, fn), nothing()) },
  workspace: {
    textDocuments: [],
    findFiles: async () => [],
    createFileSystemWatcher: () => ({ onDidChange: nothing, onDidCreate: nothing, onDidDelete: nothing, dispose() {} }),
    onDidChangeTextDocument: nothing,
  },
  tests: { createTestController: () => ({ createRunProfile: nothing, dispose() {} }) },
};
const load = Module._load;
Module._load = (request, ...rest) => (request === 'vscode' ? vscode : load(request, ...rest));
const runs = require('../runs');
const run = require('../runner');

// A CLI that reports where it ran, its arguments and its standard input.
const root = fs.mkdtempSync(path.join(os.tmpdir(), 'sw-runs-'));
const cli = path.join(root, 'stub cli');
fs.writeFileSync(cli, '#!/bin/sh\npwd -P\nprintf "%s\\n" "$@"\ncat\n', { mode: 0o755 });
runs.register({ subscriptions: [] }, () => cli, async () => []);

function source(relative, text) {
  const file = path.join(root, relative);
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
  return file;
}
source('project/stitchwort.yaml', 'sources: [src]\n');
const inProject = source('project/src/Day03/Day03.sw', 'namespace Aoc.Day03\n\ndef main (): Unit := ()\n');
const lone = source('lone/a b.sw', 'def main (): Unit := ()\n');

// What the terminal would print, given `typed` at the keyboard.
const inTerminal = (typed) =>
  cp.spawnSync(terminal.shellPath, terminal.shellArgs, { cwd: terminal.cwd, input: typed, encoding: 'utf8' }).stdout;

test('in a project, Run runs `<namespace>.main` from the project root, and the terminal stays open', async () => {
  await commands.get(run.RUN_MAIN)(inProject);
  assert.strictEqual(terminal.cwd, path.join(root, 'project'));
  const out = inTerminal('typed\n');
  assert.deepStrictEqual(out.split('\n').slice(1, 4), ['run', 'Aoc.Day03.main', 'typed']);
  assert.match(out, /press Enter to close/);
});

test('a file outside a project runs by its own name, and the terminal stays open', async () => {
  await commands.get(run.RUN_MAIN)(lone);
  assert.strictEqual(terminal.cwd, path.dirname(lone));
  const out = inTerminal('typed\n');
  assert.deepStrictEqual(out.split('\n').slice(1, 4), ['run', 'a b.sw', 'typed']);
  assert.match(out, /press Enter to close/);
});

test('Run with input file gives the picked file to the program, whatever its name', async () => {
  picked = source('in puts/it\'s "$HOME" `id`; x.txt', 'from the file\n');
  await commands.get(run.RUN_MAIN_WITH_INPUT)(inProject);
  assert.strictEqual(dialog.defaultUri.fsPath, path.join(root, 'project'));
  assert.deepStrictEqual(inTerminal('\n').split('\n').slice(1, 4), ['run', 'Aoc.Day03.main', 'from the file']);
});

test('cancelling the file picker runs nothing', async () => {
  terminal = undefined;
  picked = undefined;
  await commands.get(run.RUN_MAIN_WITH_INPUT)(lone);
  assert.strictEqual(terminal, undefined);
});

test('the input file lens goes beside each Run lens, and only those', () => {
  const lens = (command) => ({ command: { command } });
  const found = run.withInputLens([lens(run.RUN_TEST), lens(run.RUN_MAIN)], (l) => lens(run.RUN_MAIN_WITH_INPUT));
  assert.deepStrictEqual(found.map((l) => l.command.command), [run.RUN_TEST, run.RUN_MAIN, run.RUN_MAIN_WITH_INPUT]);
  assert.strictEqual(run.withInputLens(null, assert.fail), null);
});
