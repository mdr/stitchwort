# Stitchwort VS Code extension (local)

Syntax colouring for `.sw` files, and a thin client for the language server
`stitchwort lsp` (design: `docs/proposals/language-server.md`).

## Features

- **Syntax colouring.** A TextMate grammar. Tokens follow
  `crates/syntax/src/lexer.rs` (keywords, `--` line comments, no block comments,
  `"` strings with `${…}` interpolation and escapes, and `'` chars with escapes)
  and the playground highlighter in `web/index.html`. If the lexer changes,
  update `syntaxes/stitchwort.tmLanguage.json`.
  Keywords use the scope `storage.modifier` (not `keyword`, which Dark 2026
  paints coral, close to an error's red, and `keyword.control`, which default
  themes paint pink): a muted blue (#569CD6) in Dark 2026, Dark Modern and
  Dark+, and plain blue in the light themes. The `?` hole is its child,
  `storage.modifier.hole`, so a theme can colour it apart.
- **Colours come from your theme.** The extension only picks standard token
  types and scopes, never colours: keywords are the theme's modifier colour;
  functions and theorems get its function colour, whether defined in your
  project or in std; types, abilities and namespaces (the `List` of
  `List.length`) its type colour; constructors, fields and locals their own.
  `docs/proposals/vscode-colours.md` has the table for each default theme.
- `?` goal holes are highlighted; the language server shows each hole's goal on hover, in the diagnostic, and in the Goals panel.
- **What relies on a goal** is marked on its name: a hint (faint dots, not in
  Problems) on a declaration checked assuming another's goal holds, an
  information diagnostic on one that can't be checked until a goal is filled.
  Hover on the name says which goal, and where.
- **Typing symbols:** `\` and a name offers the symbol (`\subseteq` ⊆, `\supseteq` ⊇, `\cup` ∪, `\cap` ∩, `\in` ∈, `\forall` ∀, `\exists` ∃, `\to` →, `\and`, `\or`, `\neg`, `\le`, `\ge`, `\ne`, `\iff`, `\notin`); accepting it replaces the backslash and name (`unicodeInput.js`). The playground does the same, and also on Space or Tab right after a full name (`\cup` then Space types `∪ `; Tab types `∪`); the table is `unicodeSymbols.json`, shared by both.
- **From the server**, through the standard protocol: diagnostics as you type,
  go to definition, find references, hover, the outline, completion (locals,
  names in scope, members after a `.`, and library names that add their
  import), signature help in a
  call's arguments, the add-import quick fix on an unknown name, "Add the missing arms" on a non-exhaustive `match`, "Split `x` into its cases" on a variable of an arm, "Split on `x`" on a parameter's name or a `?`, inlay hints
  for the type of a `let` whose type isn't written, and semantic colours for
  names the checker resolved (functions, types, constructors, variables,
  theorems, abilities). An `include`
  path is a document link to the included file. Nothing of these is
  computed in the extension.
- **The first check in a folder.** With nothing in the project's cache and no
  library cache beside the compiler, the standard library has to be checked,
  which takes minutes. The library files that the open file uses come first,
  so its diagnostics follow as soon as `stitchwort check` would give them
  (SW-8868); then the rest of the library, and then the project's other
  files. Up to three threads share the rest (no more than `startupWorkers`,
  and one when that is `off`), about 3 GB in all while they run. The editor shows "Checking the standard library" with the number of
  files done as work-done progress all the while (SW-8850). Until it ends, an
  edit is answered first, references are the project's own, a rename says to
  try again in a moment, and a proof search or a search by type waits, as
  they read all of the library. The goals panel's context and the members
  after a `.` come as soon as the diagnostics have (SW-8879): the context is
  the one that the whole library would give, and the members are all sure to
  be there, but those that library files not checked yet add have no type
  beside them, and a few may be missing. The list then says that it isn't
  complete, so the editor asks again at the next letter. A file on its own loads only what it uses, and shows nothing.
- **Goals panel.** Run "Stitchwort: Show Goals" from the command palette: a
  panel opens beside the editor and follows the cursor, anywhere in the file
  (docs/proposals/goal-at-any-point.md, stages 1 and 3). It names the
  declaration, shows the names in scope with their types and `let` values, and
  then: `⊢ goal` in a proof, `expected T` for a program expression (with `has
  type U` below it when the expression's own type differs), `has type T` where
  only the type found is known. On a step of a proof (a `rewrite` rule, an
  arm's pattern, `match … with`, a `calc` line, a lambda's parameter, a `let`'s
  name, the `then` or `else` of `if h:`, the signature) it shows the goal
  before the step, a rewrite rule as used, and the goal after it in bold, with
  the names the step brings into scope marked `+`.
  On a `?` it asks `stitchwort/goalAt` 150 ms after the cursor or the text
  moves, and shows that hole's goal. Elsewhere it asks `stitchwort/contextAt`
  after the cursor has rested 300 ms (the server checks the file again, 0.3 to
  1.6 s on real files). An answer a later move has overtaken is dropped, and the
  previous answer stays until the next arrives. Where `contextAt` has nothing
  (a comment, a blank line) it shows the declaration's nearest `?` if it has
  one, else the last answer, dimmed. `?` goals are what the server already
  published as the blue diagnostics, so they also stay through an edit that
  doesn't parse. In a declaration that relies on another's open goal or error,
  or can't be checked until one is filled or fixed, the panel starts with a
  line saying so (`goalAt`'s `reliance`), and the place in it is a link. Hover
  on the declaration's name says the same. An open goal also puts a mark on the
  name; an error doesn't, since it would come and go as you type. Not yet:
  Next/Previous Step commands, and highlighting the
  part of a goal a step changed.
- **Run icons** (SW-1121, D2513). The server offers code lenses
  (`textDocument/codeLens`, `crates/lsp/src/lens.rs`) in every `.sw` file, a
  single file outside a project too: "▶ Run test" above each `test`, "▶ Run
  tests" above the first test when the file has more than one, and "▶ Run"
  above `main`. The commands (`stitchwort.runTest`, `.runTests`, `.runMain`)
  are implemented here in `runs.js`. A test run is `stitchwort test FILE
  [--only NAME] --json` in the file's folder (the file is saved first); for a
  file of a project it is the file's namespace instead, `stitchwort test
  Aoc.Day01.Tests --json` in the project folder (the CLI refuses a project
  file on its own), and the results are narrowed to the file. The
  result is a message, the Output channel "Stitchwort Tests" lists each test
  and for a failure the two sides, and failed tests are marked as errors in
  the file until the next edit.

  "▶ Run" runs `main` in a terminal, so that a program reading standard input
  can be typed to (end the input with Ctrl+D). In a project that is
  `stitchwort run Aoc.Year2026.Day03.main` (the file's namespace) in the
  project folder; a file outside one runs as `stitchwort run FILE`. Beside it,
  "Run with input file…" (added by the extension, not the server) asks for a
  file, starting in the project folder, and gives it to the program as
  standard input. The terminal stays open until you press Enter.
- **Testing panel** (D2245: project tests only). A Test Explorer controller,
  "Stitchwort", lists the tests of every `.sw` file under a `stitchwort.yaml`
  (project, then file, then test; listed by the server's `stitchwort/tests`
  request, or by reading the text if the server doesn't answer, and kept up
  to date as you type and as files change). Run, or Run Test at any level,
  runs `stitchwort test [NAMESPACE] [--only NAME] --json` in the project
  folder. Running a whole project splits it by namespace (the first three
  components, so one day of `aoc/` each), three runs at a time, and
  results appear as each run finishes; Stop kills the rest. A
  failure appears at the test's line (or at the false part of an `&&`) as a
  message with the two sides, shown as expected (right) and actual (left)
  when it is a comparison. A result from the cache has the description
  "cached" (and says so in the run's output). Debugging and coverage profiles
  are not offered.

  In a project file the "▶ Run test" and "▶ Run tests" icons start an ordinary
  run through this controller (named by the "Run" profile), so VS Code's
  Rerun Last Run and Rerun Failed Tests repeat them; a file outside a
  project keeps the direct run (message, Output channel, marked lines). Test
  items carry the declaration's whole range (the server's), so Run Test at
  Cursor runs the test the cursor is in. The "Run" profile supports
  continuous run (run on save), off until turned on: after each save of a `.sw`
  file, the project's tests are run again as one `stitchwort test --json`, and
  the test cache answers for the tests the edit didn't touch, so only changed
  results are reported. The pure parts (`continuousJob`, `freshResults`,
  `debounce`) are in `runner.js`.

  Keys (VS Code's own Cmd+; chords on macOS, Ctrl+; elsewhere; the extension
  adds the last two, only in Stitchwort editors; they are `package.json`
  `keybindings`, so they can be rebound):

  | Keys | Does |
  |---|---|
  | Cmd+; L | rerun the last run |
  | Cmd+; E | rerun the failed tests |
  | Cmd+; A | run all tests, every project |
  | Cmd+; F | run the tests of the current file |
  | Cmd+; C | run the test at the cursor |
  | Cmd+; Cmd+X | cancel the run |
  | Cmd+; P | `Stitchwort: Run Project Tests`, the active file's project |
  | Cmd+; W | `Stitchwort: Toggle Run Tests on Save`, VS Code's continuous run |
- **Search by Type** (docs/proposals/editor-type-search.md, stage 1).
  "Stitchwort: Search by Type…" opens a quick pick: type a query in
  `stitchwort search`'s syntax and the list updates 200 ms after typing
  stops, from the server's `stitchwort/search` request, scoped to the
  active `.sw` file with its unsaved text (with none active, any open `.sw`
  file, and Enter then goes to the definition). Only the newest query runs:
  at most one running and one waiting, the running one cancelled (the server
  stops it between candidates), and the last results stay listed until the
  next arrive, or when the query doesn't parse yet (the title says why).
  Rows: the kind's icon and the short name in the label, `: type` in the
  description, the doc's first sentence with the namespace and file in the
  detail. The type is not in the label because a quick pick sorts rows
  whose label fuzzy-matches the typed text first, and the switch that stops
  it (`sortByLabel`) is a proposed API released VS Code doesn't let
  extensions use; in the description it isn't matched, so the server's
  ranking stays except for a query by name (`TYPE_IN_LABEL` in `client.js`
  puts it back). Enter writes `insertText` over the selection (or the `?`
  the search started from) and applies `additionalTextEdits` (the import),
  in one `editor.edit`, so one undo; with Enter pressed before the newest
  query's results are in, it searches first. Buttons: go to the
  definition, copy `name : type`. On a `?` the box starts with `⊢ goal`
  (from `stitchwort/goalAt`); on a selection, with its type when the
  range hover answers for exactly that range, else the selected text. Also
  in the editor's context menu with a selection, and as "Search by type for
  this goal" among a `?`'s quick actions (offered by the extension where
  the goal diagnostic is). No default key; bind `stitchwort.searchByType`.
  `stitchwort.typeSearch.live` off: the list updates on Enter only. The
  pure parts (`typeSearchItems`, `typeSearchTitle`, `typeSearchEdits`,
  `typeSearchPrefill`, `latestWins`) are in `client.js`; the glue is
  `typeSearch.js`.
- **Rename.** F2 renames a local, hypothesis, function, theorem, type,
  constructor, field, interface method, ability operation or namespace in
  every file of the project, served by `stitchwort lsp` (`prepareRename`, `rename`).
  The renamed project is checked first, which can take a while on a large
  project: the editor shows "Renaming `x`: checking N files…" as work-done
  progress, under the request's `workDoneToken` or a token the server
  creates (`window/workDoneProgress/create`), ended when the check is done,
  whether the rename is then answered or refused. A rename that would cause
  an error or change what a declaration means is refused, with the problems
  listed. The
  server then offers a "Rename anyway" button (`window/showMessageRequest`),
  and on it applies the edit (`workspace/applyEdit`); the declarations whose
  meaning changed get a warning until the file is next edited. The extension
  has no code of its own for this. A function or a definition into `Prop`
  may be named in either case (`Positive`); the parser wants a local, a
  field and an operation in lowercase, and a type, constructor, ability and
  namespace in uppercase. A data type's names are part of its hash, so the
  trial hashes the renamed project with the old names put back. A rename of
  a constructor or field says in a message that a derived `Show` now prints
  the new name. A namespace's files named after it move with it, as
  `rename` operations in `documentChanges` (a client that takes only
  `changes` is told they weren't moved). "Rename anyway" also overrides the
  other refusals where the edit can still be made as text: a name in the
  wrong case, a place the server can't find
  to edit (the refusal lists it as `file:line:column`), and a project that
  can't be checked or has a file that doesn't parse (the edit is then given
  unchecked). It can't override a new name that isn't one identifier or is a
  keyword, a name not found, a kind of name not renamed (a test) or a
  name in the standard library: there is nothing
  to write, and the refusal has no button.
- **Formatting.** Format Document and Format Selection work, served by
  `stitchwort lsp` (a file with a syntax error is left alone). Format on save is
  on for Stitchwort files (the extension's `configurationDefaults`); to turn it
  off, set `"[stitchwort]": { "editor.formatOnSave": false }`.
- **Library source.** Definitions in the standard library open as the real
  `std/` files when the server read std from a directory (the usual case in a
  checkout, or with `STITCHWORT_STD_DIR`). Such a file gets hover, go to
  definition and references like any other, but is not checked on its own: it
  is part of the library, which the server loads when it starts, so it has no
  diagnostics and edits to it apply after a restart. When std is the bundle
  embedded in the program, definitions open as read-only documents with the
  scheme `stitchwort-std:`, whose text comes from `stitchwort std-source` (run
  by the extension).

## Settings

Every optional feature has a switch in the settings (search for "Stitchwort"),
on unless noted (D3468):

| Setting | Effect |
| --- | --- |
| `stitchwort.inlayHints.letTypes` | the type after a `let` whose type isn't written |
| `stitchwort.codeLens.run` | the "▶ Run", "Run with input file…" and "▶ Run test" icons |
| `stitchwort.proofSearch.enabled` | "Search for a proof" on a `?` (and the "Split" quick fixes there) |
| `stitchwort.proofSearch.timeLimitMs` | how long one "Search for a proof" may run (default 5000) |
| `stitchwort.semanticColours` | colours from what the checker resolved each name to |
| `stitchwort.startupWorkers` | when a project with a cold check cache opens, check it with this many workers side by side: `off`, `auto` (the default) or a number; also `STITCHWORT_STARTUP_WORKERS` for other editors |
| `stitchwort.typeSearch.live` | Search by Type's results update as you type (on Enter when off) |
| `stitchwort.goals.openAutomatically` | open the Goals panel when a `.sw` file with a `?` opens (off by default) |
| `stitchwort.path` | the `stitchwort` program (restarts the server) |
| `stitchwort.restartOnRebuild` | restart the server by itself when its program is rebuilt (on by default) |

The first six are sent to the server in `initializationOptions` and, when one
changes, in `workspace/didChangeConfiguration` (`{"settings": {"stitchwort":
…}}`; built by `serverSettings` in `client.js`). A feature that is off stays
advertised and is answered with nothing; the server then asks the editor to
refresh hints, lenses and colours. The Testing panel is not part of the run
icons setting.

## How the client finds and starts the server

On activation (a `.sw` file opens, or the workspace contains a
`stitchwort.yaml`) the extension starts `<stitchwort.path> lsp` with
`vscode-languageclient`, speaking LSP over stdio, with the first workspace
folder as the working directory. It serves `.sw` files on disk and
`stitchwort-std:` documents (bundle mode), and tells the server when a `stitchwort.yaml`
changes. Which project a file belongs to is the server's decision. The server's
log is in the "Stitchwort" output channel. Changing `stitchwort.path` restarts
it. If the program can't be run, a warning says so.

### Restart on rebuild

The extension watches the program it launches (the `stitchwort.path` setting,
or `stitchwort` found on PATH, with symlinks followed) and restarts the server
by itself, as "Stitchwort: Restart Server" does, when it is rebuilt: no window
reload after `task build`. It watches the program's folder with `fs.watch` and
also stats the file every 2 s, then waits until the file has stopped changing
for half a second and is a non-empty executable: a build writes it in steps,
and may replace it. If the program vanishes mid-build the running server stays
until a complete one is back. A "Stitchwort: server restarted (new build)"
note shows in the status bar for 5 s. Turn it off with
`stitchwort.restartOnRebuild`. The logic is `rebuild.js`.

When the installed extension is newer than the running one (a higher version
folder, or this folder reinstalled), a notification offers "Reload Window".
The extension never reloads the window itself: new extension code only loads
on a reload.

## Recovery messages

The server catches internal errors and tells the editor in a pop-up; these
are bugs in the server, not errors in your program. The "Stitchwort" output
channel has the details. Each pop-up about an internal error is sent as a
`window/showMessageRequest` with a **Restart Server** button: picking it runs
the extension's "Stitchwort: Restart Server" command, which restarts the
server without a window reload (the extension catches the reply and runs
the command; the server can't restart itself). The whole window can still be
reloaded as before.

- **"Stitchwort hit an internal error and recovered. Details are in the
  Stitchwort output; please report it."** A checker or proof-search thread
  panicked, and the server restarted that part and carried on. It is shown
  once per session. Read the output channel and report the crash.
- **"Stitchwort stopped checking after an internal error. Restart the
  server."** The checker ended and a replacement could not be started, so
  diagnostics have stopped. Restart the server (or reload the window).
- **"Stitchwort stopped checking after repeated internal errors. Edits no
  longer try again: restart the server."** Checking used up its session-wide restart
  budget, so it has stopped for every project. Restart the server (or
  reload the window).
- **"Stitchwort stopped checking `<project>` after repeated internal
  errors. Edit one of its files to try again; if that keeps failing,
  restart the server."** Two internal errors with no edit between them.
  Each edit to the project tries it again.
- **"Stitchwort stopped checking `<project>` after repeated internal
  errors. Edits no longer try again: restart the server."** That project
  has had more than five internal errors in three minutes, so that an error
  that comes back at each edit doesn't keep the computer busy. Restart the
  server (or reload the window). Other projects keep checking.
- **"Stitchwort stopped running proof searches after repeated internal
  errors. Restart the server to get them back."** The pool behind "Search
  for a proof" and the proof quick fixes has stopped; diagnostics keep
  working. Restart the server (or reload the window) to get them back.
- **The standard library can't be found or read.** The server shows that
  error, naming the directory it tried and suggesting `--std-dir` or
  `STITCHWORT_STD_DIR`, and stops. Fix the location and reload the window.
  This error is a plain message before the server starts, with no Restart
  Server button.

The "Rename anyway" question (see **Rename** above) is a normal refusal,
not one of these.

## The command line program

Build it and make it findable:

    cargo build --release -p stitchwort-cli     # in a checkout of this repo

and then either put `target/release` on PATH or set `stitchwort.path` in the
settings to the program (default `stitchwort`, looked up on PATH). It's a
machine-scoped setting, so a workspace can't redirect it.

## Install

    ./editors/vscode/install.sh

It installs the one npm dependency (`vscode-languageclient`, exact version in
`package.json` and `package-lock.json`), packages this folder as a `.vsix` and
runs `code --install-extension` (modern VS Code ignores folders symlinked into
`~/.vscode/extensions`). A window that has the extension open offers "Reload
Window" in a notification a moment later; or run "Developer: Reload Window".
Rerun it after changing the extension. A rebuilt `stitchwort` program needs no
reload at all (see "Restart on rebuild").

## Tests

    task test:vscode    # or: node --test "editors/vscode/test/*.test.js"

`client.js` (how the server is started, which documents it serves) and
`rebuild.js` (the rebuild watcher, with a fake clock) don't
import `vscode`, so they are tested directly. `test/fake-server.js` is a tiny LSP
server over stdio with canned answers to the standard methods (full-text sync,
publishDiagnostics, definition, hover, references, documentSymbol); the tests
start it the way the client starts the real one. `task test:vscode` runs
`npm ci` first if `node_modules` is missing.

`runner.js` (the CLI arguments and JSON, finding a file's project, reading test
declarations) is tested against a stub program in `test/runner.test.js`; the
glue in `runs.js` is not.

The VS Code glue in `extension.js` and `typeSearch.js` isn't covered by tests
(the Goals panel's page body, `goalHtml`, is, in `client.js`, as are Search by
Type's rows, edits, prefill and scheduling).

### End-to-end check (with the real server)

Build the CLI, install the extension, open `aoc/` in VS Code, then: type an
error into a `.sw` file without saving and see the squiggle; F12 on a name,
Shift-F12 on a definition, hover on a use, and the outline (Cmd-Shift-O) give
the answers they gave before; write a `?` as a proof and run "Stitchwort: Show Goals": the panel shows the
goal, follows the cursor and updates as you type; F12 on a library name opens the library file
(a `stitchwort-std:` document in bundle mode); set `stitchwort.path` to a wrong path and see the warning. Open `docs/tutorial/01-proving-programs.sw`: "▶ Run test" appears above tests and works (a file outside a project); open `aoc/` and see the Testing panel list the days' tests, run one, and break one to see the failure at its line. In a `.sw` file run "Stitchwort: Search by Type…", type `Nat -> List _ -> List _`, see the list update as you type, press Enter and see the name and its import go in (one Cmd-Z takes both out).

## Uninstall

    code --uninstall-extension local.stitchwort
