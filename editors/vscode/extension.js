'use strict';
// Stitchwort VS Code extension: a thin client for `stitchwort lsp` (see
// docs/proposals/language-server.md). The server does diagnostics, definition,
// hover, references and the outline; `vscode-languageclient` carries them.
// What stays here: starting the server, and the text of library files
// (`stitchwort-std:`, from `stitchwort std-source`), and the run icons and the
// Testing panel (runs.js), which run the CLI, and the Search by Type box
// (typeSearch.js). The grammar and language
// configuration are declarative, in package.json.

const vscode = require('vscode');
const cp = require('child_process');
const { LanguageClient } = require('vscode-languageclient/node');
const cfg = require('./client');
const runs = require('./runs');
const runner = require('./runner');
const typeSearch = require('./typeSearch');
const fs = require('fs');
const path = require('path');
const rebuild = require('./rebuild');
const unicodeInput = require('./unicodeInput');

/** @type {LanguageClient | undefined} */
let client;
/** @type {Promise<void> | undefined} resolves when the server is up */
let clientStarted;
let warnedMissingCli = false;

function configuredPath() {
  return vscode.workspace.getConfiguration('stitchwort').get('path');
}

// A server's message with buttons (`window/showMessageRequest`), shown the
// way vscode-languageclient shows it, except that the recovery notices'
// "Restart Server" button runs this extension's command: the server can't
// restart itself.
function showMessageRequest(params) {
  const show = (message, ...items) => {
    switch (params.type) {
      case 1: // LSP MessageType.Error
        return vscode.window.showErrorMessage(message, ...items);
      case 2: // LSP MessageType.Warning
        return vscode.window.showWarningMessage(message, ...items);
      default:
        return vscode.window.showInformationMessage(message, ...items);
    }
  };
  return show(params.message, ...(params.actions || [])).then((picked) => {
    if (picked && picked.title === 'Restart Server') {
      // After the answer goes back: stopping the client closes the connection.
      setTimeout(() => vscode.commands.executeCommand('stitchwort.restartServer'), 0);
    }
    return picked;
  });
}

// The settings the server reads, from the user's configuration.
function serverSettings() {
  const config = vscode.workspace.getConfiguration('stitchwort');
  return cfg.serverSettings((name) => config.get(name));
}

function startClient() {
  const folder = (vscode.workspace.workspaceFolders || [])[0];
  const s = cfg.serverCommand(configuredPath(), folder && folder.uri.fsPath);
  const serverOptions = {
    command: s.command,
    args: s.args,
    // No `transport`: an Executable without one still talks over stdio, while
    // TransportKind.stdio appends `--stdio`, which `stitchwort lsp` rejects.
    options: s.options,
  };
  const clientOptions = {
    documentSelector: cfg.documentSelector,
    initializationOptions: serverSettings(),
    synchronize: {
      fileEvents: vscode.workspace.createFileSystemWatcher(cfg.watchedGlob),
    },
    outputChannelName: 'Stitchwort',
    middleware: {
      // "Search for a proof" runs the search now, with progress, and offers
      // what it finds (the server answers the code action without searching).
      executeCommand(command, args, next) {
        if (command === cfg.SELECT_RANGE) return selectRange(args[0]);
        if (command !== cfg.SEARCH_PROOF) return next(command, args);
        return searchForProof(args[0]);
      },
      // The server's "Run" lens gets "Run with input file…" beside it.
      provideCodeLenses(document, token, next) {
        return Promise.resolve(next(document, token)).then((lenses) =>
          runner.withInputLens(lenses, (l) => new vscode.CodeLens(l.range, {
            title: 'Run with input file…',
            command: runner.RUN_MAIN_WITH_INPUT,
            arguments: l.command.arguments,
          })),
        );
      },
      // Hovering inside a selection asks for the selected expression's type.
      provideHover(document, position, token, next) {
        const editor = vscode.window.activeTextEditor;
        const params =
          editor &&
          editor.document === document &&
          cfg.hoverRangeParams(document.uri.toString(), position, editor.selection);
        if (!params) return next(document, position, token);
        return client.sendRequest('textDocument/hover', params, token).then(
          (result) => (result ? client.protocol2CodeConverter.asHover(result) : null),
          () => next(document, position, token),
        );
      },
    },
  };
  client = new LanguageClient('stitchwort', 'Stitchwort', serverOptions, clientOptions);
  // The client's own handler sends the chosen button to the server and no
  // further; ours catches the "Restart Server" one here.
  client.onRequest('window/showMessageRequest', showMessageRequest);
  clientStarted = client.start();
  clientStarted.catch((err) => {
    if (!warnedMissingCli) {
      warnedMissingCli = true;
      vscode.window.showWarningMessage(
        `Stitchwort: can't run \`${s.command} lsp\` (${err.message}). Build the CLI and put it on PATH, or set stitchwort.path.`,
      );
    }
  });
}

// The cursor goes to the first `?` a split added (D3530): the server's code
// action carries this command, which VS Code runs after applying the edit
// (a WorkspaceEdit can't move the cursor).
async function selectRange({ uri, range }) {
  const c = client;
  const editor = vscode.window.visibleTextEditors.find((e) => e.document.uri.toString() === uri);
  if (!c || !editor) return;
  const where = c.protocol2CodeConverter.asRange(range);
  editor.selection = new vscode.Selection(where.start, where.end);
  editor.revealRange(where);
}

// The search a "Search for a proof" action asks for: runs on the server while a
// cancellable progress notification shows, then a pick of the proofs found
// (the best first) whose choice replaces the `?`. A single proof is inserted
// at once (D3532). A text that moved on is applied to only while the `?` is
// still where the search started.
async function searchForProof({ uri, range }) {
  const c = client;
  if (!c) return;
  let answer;
  try {
    answer = await vscode.window.withProgress(
      { location: vscode.ProgressLocation.Notification, title: 'Stitchwort: searching for a proof…', cancellable: true },
      (_, token) => c.sendRequest('workspace/executeCommand', { command: cfg.SEARCH_PROOF, arguments: [{ uri, range }] }, token),
    );
  } catch (err) {
    if (err && err.code !== -32800) vscode.window.showWarningMessage(`Stitchwort: ${err.message}`);
    return;
  }
  if (!answer) {
    vscode.window.showInformationMessage('Stitchwort: the file changed during the search; try again.');
    return;
  }
  const picks = cfg.proofPicks(answer);
  if (!picks.length) {
    vscode.window.showInformationMessage(cfg.noProofMessage(answer.timeLimitMs));
    return;
  }
  const picked =
    picks.length === 1
      ? picks[0]
      : await vscode.window.showQuickPick(picks, {
          title: 'Replace ? with a proof',
          placeHolder: 'Proofs that close the goal, best first',
        });
  if (!picked) return;
  const document = await vscode.workspace.openTextDocument(vscode.Uri.parse(uri));
  const where = c.protocol2CodeConverter.asRange(answer.range);
  if (!cfg.proofStillApplies(answer, document.version, document.getText(where))) {
    vscode.window.showWarningMessage('Stitchwort: the ? has moved since the search; no proof was inserted.');
    return;
  }
  const edit = new vscode.WorkspaceEdit();
  edit.replace(document.uri, where, picked.proof.newText);
  if (!(await vscode.workspace.applyEdit(edit))) return;
  const editor = vscode.window.visibleTextEditors.find((e) => e.document.uri.toString() === document.uri.toString());
  if (editor) {
    const end = document.positionAt(document.offsetAt(where.start) + picked.proof.newText.length);
    editor.selection = new vscode.Selection(end, end);
  }
  if (picks.length === 1) vscode.window.showInformationMessage(cfg.provedMessage(picked.proof.newText));
}

const restart = rebuild.createRestarter({
  stop: () => stopClient(),
  start: () => startClient(),
});

async function restartServer() {
  warnedMissingCli = false;
  await restart();
  rebasePending();
}

// ---- Restart on rebuild -----------------------------------------------------
// The decisions are in rebuild.js; this is the glue to the file system, the
// settings and the window.

/** @type {ReturnType<typeof rebuild.createBinaryWatcher> | undefined} */
let binaryWatcher;

const rebasePending = () => binaryWatcher && binaryWatcher.rebase();

function serverBinary() {
  return rebuild.resolveExecutable(cfg.cliPath(configuredPath()), process.env.PATH);
}

function statBinary() {
  const p = serverBinary();
  if (!p) return null;
  const st = fs.statSync(p);
  return { mtimeMs: st.mtimeMs, size: st.size, ino: st.ino, mode: st.mode, isFile: st.isFile() };
}

// fs.watch on the folders holding the binary and the link to it (a build
// replaces the file, which a watch on the file itself would lose), told apart
// from other files in them by name. Errors are ignored: the watcher also polls.
function watchBinaryFolders(trigger) {
  const command = cfg.cliPath(configuredPath());
  const names = new Set([path.basename(command)]);
  const dirs = new Set();
  const resolved = serverBinary();
  if (resolved) {
    names.add(path.basename(resolved));
    dirs.add(path.dirname(resolved));
  }
  if (command.includes('/')) dirs.add(path.dirname(path.resolve(command)));
  const watchers = [];
  for (const dir of dirs) {
    try {
      const w = fs.watch(dir, (_, name) => {
        if (!name || names.has(String(name))) trigger();
      });
      w.on('error', () => {});
      watchers.push(w);
    } catch {
      // the folder is gone; polling carries on
    }
  }
  return () => watchers.forEach((w) => w.close());
}

function startBinaryWatcher() {
  stopBinaryWatcher();
  if (!vscode.workspace.getConfiguration('stitchwort').get('restartOnRebuild')) return;
  binaryWatcher = rebuild.createBinaryWatcher({
    stat: statBinary,
    watch: watchBinaryFolders,
    setTimer: (fn, ms) => setTimeout(fn, ms),
    clearTimer: (h) => clearTimeout(h),
    onRebuilt: async () => {
      await restartServer();
      vscode.window.setStatusBarMessage('Stitchwort: server restarted (new build)', 5000);
    },
  });
  binaryWatcher.start();
}

function stopBinaryWatcher() {
  if (binaryWatcher) binaryWatcher.dispose();
  binaryWatcher = undefined;
}

// The extension itself: the running code is what was loaded at activation, so
// a later install (a newer version's folder, or this folder rewritten) is
// offered as a window reload, never done for the user.
function watchExtensionInstall(context) {
  const dir = path.basename(context.extensionPath);
  const parent = path.dirname(context.extensionPath);
  const mtime = (d) => {
    try {
      return fs.statSync(path.join(parent, d, 'package.json')).mtimeMs;
    } catch {
      return null;
    }
  };
  const running = {
    version: context.extension.packageJSON.version,
    dir,
    installedAt: mtime(dir),
  };
  let offered = null;
  let timer;
  const check = () => {
    let dirs;
    try {
      dirs = fs.readdirSync(parent);
    } catch {
      return;
    }
    const why = rebuild.newerExtension(running, { dirs, installedAt: mtime });
    if (!why || why === offered) return;
    offered = why;
    vscode.window
      .showInformationMessage(`Stitchwort: a newer version of the extension is installed (${why}).`, 'Reload Window')
      .then((choice) => {
        if (choice === 'Reload Window') vscode.commands.executeCommand('workbench.action.reloadWindow');
      });
  };
  const later = () => {
    clearTimeout(timer);
    timer = setTimeout(check, 1500);
  };
  let watcher;
  try {
    watcher = fs.watch(parent, later);
    watcher.on('error', () => {});
  } catch {
    // no watch: the interval below still looks
  }
  const interval = setInterval(check, 30_000);
  context.subscriptions.push({
    dispose() {
      clearTimeout(timer);
      clearInterval(interval);
      if (watcher) watcher.close();
    },
  });
}

function stopClient() {
  const c = client;
  client = undefined;
  return c ? c.stop() : undefined;
}

// Read-only text of embedded library files: stitchwort-std:List/Toolkit.sw.
// Used only when the server's std is the embedded bundle; with a std
// directory it names the real files (`file:` URIs) instead.
const stdContent = {
  provideTextDocumentContent(uri) {
    const std = uri.path.replace(/^\//, '');
    return new Promise((resolve) => {
      cp.execFile(
        cfg.cliPath(configuredPath()),
        ['std-source', std],
        { maxBuffer: 64 * 1024 * 1024 },
        (err, stdout) => resolve(err ? `-- can't read ${std}: ${err.message}\n` : stdout),
      );
    });
  },
};

// The Goals panel follows the cursor everywhere (docs/proposals/
// goal-at-any-point.md, stage 1). `stitchwort/goalAt` answers from the goals
// the server already published, so it is cheap and asked 150 ms after the
// cursor or the text moves. When the cursor isn't on a hole, the goal or
// expected type of the expression there is `stitchwort/contextAt`, which
// checks the file again (0.3 to 1.6 s on real files), so it is asked only
// after the cursor has rested 300 ms. An answer that a later move has
// overtaken is dropped, and the last answer stays on screen until the next
// arrives.
const GOAL_DEBOUNCE_MS = 150;
const CONTEXT_DEBOUNCE_MS = 300;
/** @type {vscode.WebviewPanel | undefined} */
let goalPanel;
let goalTimer;
let contextTimer;
let goalAsked = 0;
/** The body last shown for an answer, kept while the next is pending. */
let lastBody;

const goalPage = (body) => `<!doctype html><html><head><meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline';">
<style>
body { font-family: var(--vscode-editor-font-family, monospace); font-size: var(--vscode-editor-font-size, 13px); padding: 8px; }
.owner { opacity: 0.7; margin-bottom: 6px; }
.reliance { white-space: pre-wrap; margin-bottom: 6px; }
.h, .goal { white-space: pre-wrap; margin: 2px 0; }
.n { color: var(--vscode-symbolIcon-variableForeground, var(--vscode-textLink-foreground)); }
.v { opacity: 0.8; }
.goal { border-top: 1px solid var(--vscode-panel-border); margin-top: 8px; padding-top: 8px; font-weight: bold; }
.before, .rule, .found { white-space: pre-wrap; margin: 2px 0; opacity: 0.75; }
.before { border-top: 1px solid var(--vscode-panel-border); margin-top: 8px; padding-top: 8px; }
.computed { white-space: pre-wrap; margin: 2px 0; opacity: 0.6; }
.before + .rule + .goal, .before + .goal, .rule + .goal { border-top: none; margin-top: 2px; padding-top: 0; }
.added { color: var(--vscode-gitDecoration-addedResourceForeground); }
.label { opacity: 0.7; }
.none, .stale { opacity: 0.6; }
.note { font-style: italic; margin: 0 0 6px; }
</style></head><body>${body}</body></html>`;

function showGoal(body) {
  lastBody = body;
  if (goalPanel) goalPanel.webview.html = goalPage(body);
}

// An answer from the server, or null if there is none or the request failed
// (a request the server superseded fails too).
async function ask(method, editor) {
  try {
    return await client.sendRequest(method, {
      textDocument: { uri: editor.document.uri.toString() },
      position: { line: editor.selection.active.line, character: editor.selection.active.character },
    });
  } catch (err) {
    return null;
  }
}

async function refreshGoal() {
  const editor = vscode.window.activeTextEditor;
  if (!goalPanel || !client || !editor || editor.document.languageId !== cfg.LANGUAGE) return;
  const asked = goalAsked;
  const goal = await ask(cfg.GOAL_AT, editor);
  // A newer question was sent meanwhile: its answer is the one to show.
  if (asked !== goalAsked) return;
  const position = editor.selection.active;
  if (cfg.goalIsHere(goal, position)) return showGoal(cfg.panelBody(goal, null, position));
  // Not on a hole: the nearest hole of the declaration is only a fallback.
  // Meanwhile the previous answer stays.
  clearTimeout(contextTimer);
  contextTimer = setTimeout(async () => {
    const context = await ask(cfg.CONTEXT_AT, editor);
    if (asked !== goalAsked || !goalPanel) return;
    const body = cfg.panelBody(goal, context, position);
    showGoal(body === null ? cfg.staleBody(lastBody) : body);
  }, CONTEXT_DEBOUNCE_MS - GOAL_DEBOUNCE_MS);
}

// Shows a place the panel links to, in the editor beside it. `range` is the
// server's.
function openPlace(uri, range) {
  const { start, end } = range;
  return vscode.window.showTextDocument(vscode.Uri.parse(uri), {
    viewColumn: vscode.window.visibleTextEditors[0]?.viewColumn ?? vscode.ViewColumn.One,
    selection: new vscode.Range(start.line, start.character, end.line, end.character),
  });
}

function scheduleGoal() {
  if (!goalPanel) return;
  clearTimeout(goalTimer);
  clearTimeout(contextTimer);
  goalAsked++; // answers to questions sent before this move are dropped
  goalTimer = setTimeout(refreshGoal, GOAL_DEBOUNCE_MS);
}

function openGoalPanel() {
  if (goalPanel) {
    goalPanel.reveal(undefined, true);
  } else {
    goalPanel = vscode.window.createWebviewPanel(
      'stitchwortGoals',
      'Stitchwort Goals',
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
      { enableScripts: false, enableCommandUris: [cfg.OPEN_PLACE] },
    );
    goalPanel.onDidDispose(() => {
      goalPanel = undefined;
      lastBody = undefined;
      clearTimeout(goalTimer);
      clearTimeout(contextTimer);
    });
  }
  showGoal(cfg.goalHtml(null));
  refreshGoal();
}

// With `stitchwort.goals.openAutomatically`, the Goals panel opens when a
// `.sw` file with a `?` is opened (once per file, and not again after the
// panel is closed by hand).
const goalsOffered = new Set();
function openGoalsFor(document) {
  if (!document || document.languageId !== cfg.LANGUAGE || document.uri.scheme !== 'file') return;
  const key = document.uri.toString();
  if (goalsOffered.has(key)) return;
  if (!vscode.workspace.getConfiguration('stitchwort').get('goals.openAutomatically')) return;
  if (!cfg.mentionsGoal(document.getText())) return;
  goalsOffered.add(key);
  if (!goalPanel) openGoalPanel();
}

function activate(context) {
  context.subscriptions.push(
    unicodeInput.register(vscode),
    vscode.commands.registerCommand('stitchwort.showGoals', openGoalPanel),
    vscode.commands.registerCommand(cfg.OPEN_PLACE, openPlace),
    vscode.commands.registerCommand('stitchwort.restartServer', restartServer),
    vscode.window.onDidChangeTextEditorSelection(scheduleGoal),
    vscode.window.onDidChangeActiveTextEditor(scheduleGoal),
    // Diagnostics (so goals) arrive a moment after the text changes.
    vscode.languages.onDidChangeDiagnostics(scheduleGoal),
    vscode.workspace.registerTextDocumentContentProvider(cfg.STD_SCHEME, stdContent),
    vscode.workspace.onDidChangeConfiguration(async (e) => {
      if (e.affectsConfiguration('stitchwort.path')) {
        await restartServer();
        startBinaryWatcher();
      } else if (e.affectsConfiguration('stitchwort.restartOnRebuild')) {
        startBinaryWatcher();
      } else if (e.affectsConfiguration('stitchwort') && client) {
        // The server asks the editor to redraw hints, lenses and colours.
        client.sendNotification('workspace/didChangeConfiguration', {
          settings: { stitchwort: serverSettings() },
        });
      }
    }),
    vscode.workspace.onDidOpenTextDocument(openGoalsFor),
    vscode.window.onDidChangeActiveTextEditor((editor) => editor && openGoalsFor(editor.document)),
    { dispose: stopClient },
    { dispose: stopBinaryWatcher },
  );
  startClient();
  startBinaryWatcher();
  watchExtensionInstall(context);
  for (const document of vscode.workspace.textDocuments) openGoalsFor(document);
  // The server's list of a file's tests; rejects when there's no server, and
  // the Testing panel then reads the text instead.
  const serverTests = async (uri) => {
    const c = client;
    if (!c || !clientStarted) throw new Error('no server');
    await clientStarted;
    return c.sendRequest(cfg.TESTS, { textDocument: { uri } });
  };
  runs.register(context, () => cfg.cliPath(configuredPath()), serverTests);
  // The server once it's up, for Search by Type.
  typeSearch.register(context, async () => {
    const c = client;
    if (!c || !clientStarted) return undefined;
    await clientStarted;
    return c;
  });
}

function deactivate() {
  return stopClient();
}

module.exports = { activate, deactivate };
