# `stitchwort lint`: weaknesses spotted, fixes offered

**Status:** accepted (D3785, D3786, D3787, Matt, 28 Nov 2026); stage L0
built (SW-5065, 28 Nov 2026), L1 built (SW-5066, 28 Nov 2026), L2 built (SW-5067, 28 Nov 2026), L4 built (SW-5069, 28 Nov 2026), the rest to come. Written on 28 November 2026
from `main` at `ba4e4bec9`. Claims
about Stitchwort are read from the code at that commit; claims about LSP,
VS Code and CodeMirror cite the source read while writing (§9).

## Summary and recommendation

Matt asked (28 Nov, D3785) for "a tool to spot coding weaknesses and if
possible able to autofix them if that mode is enabled", with hints and
offers to fix in VS Code and the playground; some lints warnings, some
"more situational and might just be offered as informational".

**The problem.** The house rules (clause lambdas, `.toSet`, named
arguments, proposition records, `Set.insertNew`) live in `CLAUDE.md` and
the proving guide, so they are kept by agents remembering them and by
review. The checker already has about 30 `W-` warnings, and a handful of
them have quick fixes (`crates/driver/src/fixes.rs`), but there is no way
to turn one off, to say "this one is only a suggestion", or to apply the
fixes in bulk.

**The change.**

1. **Lints are a layer on the checker**, not a separate pass: each runs on
   a checked declaration, with its syntax and what the checker resolved
   (which `Some` is `Option.Some`, what type `xs` has, which function a
   call is). Their findings are diagnostics like any other, cached with
   the namespace, so the editor and playground get them for free.
2. **Two levels**: *warning* (almost always worth fixing; shown by `check`
   and in VS Code's Problems) and *hint* (situational; a faint mark and a
   lightbulb in the editor, not in Problems, listed by `stitchwort lint`).
   Plus `error` and `off` from project config.
3. **Fixes are exact edits** with a safety class. `stitchwort lint --fix`
   applies every fix whose class guarantees meaning, after a trial check
   that the project still checks and the hashes hold as the class
   promises; `--fix=NAME` applies one lint's fixes, including the classes
   only a trial can vouch for. The editor offers the same fixes as code
   actions.
4. **Names**: lint codes are `L-NAME` (`L-MATCH-SOME`), configured in
   `stitchwort.yaml` as `lint: match-some: hint` and silenced on one
   declaration with `@[allow "match-some"]`. The style warnings among
   today's `W-` codes become lints; the warnings about meaning stay
   checker diagnostics.

**What it should do.** Estimated by grep (§5): the first ten lints would
fire roughly 40 to 80 times as warnings across `aoc/`, std and
`tools/fmt` today (most of the clause-lambda cases have already been swept
by hand), and several hundred times as hints (mostly `named-arguments`
in `tools/fmt` and `.right.right` take-aparts). The check-time cost should
be a small fraction of `check` (estimated under 2%: one walk over each
declaration's syntax with lookups into tables the checker fills anyway),
and zero on a cached namespace.

**Recommendation:** build it in the stages of §7, starting with the
framework and the three clause-lambda lints, then `--fix` with the trial
check. D3786 (where lints show) and D3787 (the names) are Matt's.

## 1. Where lints run

### 1.1 A layer on the checker, not a syntax pass

Of the first ten lints (§5), what each needs to be right:

| Lint | Needs | Why syntax alone is wrong |
|---|---|---|
| `match-some`, `match-lambda`, `matches` | syntax, plus name resolution of `Some`, `None`, `True`, `False` | a user type may have its own `Some` or `True` (2024 day 24 has gates called `And` and `Or`) |
| `to-set` | the type of `xs` (`List`), resolution of `Set.fromList` | `Set.fromList` might be a user's own `Set` |
| `insert-new` | types: `s` is a `Set`, the two keys are the same expression | `contains` and `insert` exist on `Map`, `List` and user types |
| `conjunction-record` | the statement as checked (how many `∧`s after unfolding notation), and at a use, that `.right` is `And.right` | `.right` may be a record's field |
| `named-arguments` | the callee and its parameter names; which arguments are literals of `Nat`, `Int` or `Bool` | the parameter names are in the callee's declaration, often another file |
| `option-map` | the scrutinee is an `Option` | |
| `bool-compare` | the operand is a `Bool` and `==` is `Bool`'s | `x == True` on a user type with a `True` constructor |
| `is-empty` | `.length` is `List.length` | `Vec.length`, `Text.length` |

Every one needs at least resolved names, and most need types. A syntax-only
pass (over the lossless tree, as the formatter reads it) could approximate
the first three, but would misfire on shadowed constructors and couldn't
offer the rest; two passes with two ways of reporting would be worse than
one. So lints run **in the checker, after a declaration checks**, reading:

- the declaration's syntax (`crates/syntax`'s `ast`), with spans for the
  edits;
- what the checker already records per span for the editor: the resolved
  head of each name and dot call (the code navigation refs) and the types
  it shows on hover. Where a lint needs a fact the checker doesn't keep, it
  is added to that table, not recomputed.

A declaration that doesn't check gets no lints: its findings would be about
code that may change, and the errors come first.

Precedent: `W-ARROW-FORALL`, `W-THEOREM-FORALL` (`Session::statement_style`
in the driver, after elaboration), `W-RANGE-IN-BRACKETS` and
`W-REWRITE-THEN-*` are lints in all but name already, computed this way.

### 1.2 Cost

- **`check`:** each lint is a pattern over one declaration's syntax, with
  constant-time lookups into the span tables. Estimated under 2% of check
  time; stage L0 measures it on one AoC day and std's `List` namespace, and
  the budget is 5%, past which a lint moves to `stitchwort lint` only.
- **Cache:** lint findings are cached with the namespace's other warnings
  (the check cache already replays warnings), at every level including
  `off`; the level is applied when they are reported. So changing
  `stitchwort.yaml`'s `lint:` section re-reports without re-checking, and
  the cache key doesn't depend on it. A new lint, or a changed one, is a
  binary change and invalidates the cache as any checker change does.
- **Language server and playground:** the lints arrive with the
  diagnostics of the check the server already runs; there is no second
  pass. Fixes are computed when the editor asks for code actions, from the
  diagnostic's data, as `fixes_for` does today.

### 1.3 `check` and `stitchwort lint`

| | `stitchwort check` | `stitchwort lint` |
|---|---|---|
| Errors, goals, checker warnings | shown | shown |
| Warning-level lints | shown, as today's warnings are | shown |
| Hint-level lints | counted in the summary line (`and 14 hints: stitchwort lint`) | shown |
| Exit status | 1 on an error or an open goal (unless `open-goals: warn`); warnings never fail it | 1 also when any warning-level lint fires, so an agent or CI can require a clean run |
| Fixes | `try:` lines, as today | `--fix`, `--fix=NAME`, `--dry-run` (prints the edits), `--json` |
| Targets | namespaces, files, `--std` | the same |

`lint` is `check` with every level shown and the fix modes; it shares the
cache, so after a `check` it costs only the report. Showing warning-level
lints in `check` is deliberate: agents run `check`, not `lint`, and a
warning they never see changes nothing (D3786).

A lint at level `error` (set in config) fails `check`. The standard
library already treats four warnings as errors in a library file
(`library.rs`: `W-RECEIVER-NOT-FIRST`, `W-REDUNDANT`, `W-NO-EFFECT`,
`W-DOC-LINK`, D306); that hard-wired list becomes std's level table, in the
same form as a project's config.

## 2. Levels

### 2.1 What the levels mean

- **warning**: almost always worth fixing; if it isn't, the code is unusual
  enough to deserve an `@[allow]` that says so. Shown by `check`, in
  Problems, and fixed by `lint --fix` when the fix is safe.
- **hint**: a suggestion whose value depends on the code around it (named
  arguments in a proof term full of lemma arguments are noise; a nested
  `match` on two options may read better than `flatMap`). The person or
  agent decides. Never counted as a problem.
- **error** and **off**: only from config (§4).

Each lint has a default level, listed in §5.

### 2.2 In VS Code (LSP)

The language server sends each lint as an LSP `Diagnostic` with:

| Level | `DiagnosticSeverity` | Shown |
|---|---|---|
| error | 1 Error | red squiggle, Problems |
| warning | 2 Warning | yellow squiggle, Problems |
| hint | **4 Hint** | a hint squiggle (`editorHint.foreground`), not in Problems |

- The LSP 3.17 specification defines `DiagnosticSeverity` as 1 Error, 2
  Warning, 3 Information ("Reports an information") and 4 Hint ("Reports a
  hint") [lsp]. VS Code's own API documents `Hint` as "something to hint to
  a better way of doing it, like proposing a refactoring" and
  `Information` as "something to inform about but not a problem"
  [vscode.d.ts].
- VS Code's Problems view reads only Error, Warning and Info markers:
  `markersView.ts` asks the marker service for `MarkerSeverity.Error |
  MarkerSeverity.Warning | MarkerSeverity.Info` [markersView]. So a Hint
  stays in the editor and out of Problems, which is what Matt asked for.
  Information would put hints in Problems, and it is already taken: open
  goals (`?`) are sent as Information (`crates/lsp/src/lib.rs`, the
  `Severity::Goal` arm), and the editor's goal view picks them out by that
  severity. So hints use 4, never 3.
- `DiagnosticTag.Unnecessary` (since 3.15: "Unused or unnecessary code.
  Clients are allowed to render diagnostics with this tag faded out instead
  of having an error squiggle") [lsp] is set on lints whose fix deletes
  code: an unused `decreasing`, a redundant `then byComputing`, an unused
  `facts` item. `W-UNREACHABLE` already has it. `Deprecated` (strike
  through) isn't used.
- Each lint diagnostic carries its code (`L-MATCH-SOME`), a
  `codeDescription` link to its entry in the guide, and `data` with what
  the fix needs, as the import and missing-arm fixes do now.

**Code actions.** For each lint diagnostic in the requested range, the
server returns its fix as a `CodeAction` with `diagnostics: [d]` and the
edit:

- kind `quickfix` for a warning ("Base kind for quickfix actions") and
  `refactor.rewrite` for a hint ("Base kind for refactoring rewrite
  actions") [lsp], so a hint's fix sits with the refactorings in the
  lightbulb menu, not with the fixes for problems;
- `isPreferred: true` (since 3.15: "Preferred actions are used by the
  `auto fix` command and can be targeted by keybindings") [lsp] only for a
  warning's fix of a class `lint --fix` would apply (§3.2);
- one `source.fixAll.stitchwort` action per file (`source.fixAll` is since
  3.17: "'Fix all' actions automatically fix errors that have a clear fix
  that do not require user input. They should not suppress errors or
  perform unsafe fixes") [lsp], with the fixes `lint --fix` would make in
  that file. The spec's "no unsafe fixes" is the same line §3.2 draws.
- "Allow `match-some` on `evens`" as a further `quickfix`, which adds the
  `@[allow "match-some"]` line.

Where the lightbulb appears: VS Code asks for code actions at the cursor
(trigger kind Automatic, since 3.17 [lsp]) whether or not a diagnostic is
there, and shows the lightbulb when any come back [inferred; not checked
against VS Code's source]. So a hint's rewrite is offered when the cursor is
on it.

### 2.3 In the playground

The playground's editor is CodeMirror 6 with `@codemirror/lsp-client`
6.3.0 and `@codemirror/lint` 6.9.7 (`web/editor/package.json`), talking to
the same server built for wasm (`crates/web`). Read from their sources in
`web/editor/node_modules`:

- `lsp-client` maps LSP severity 1 to `"error"`, 2 to `"warning"`, 3 to
  `"info"` and anything else to `"hint"` (`toSeverity`), so Hint arrives
  as CodeMirror's `"hint"` [cm-lsp].
- `@codemirror/lint` draws a hint as a blue-violet (`#66d`) underline and
  gutter mark, the weakest of its four levels (`.cm-lintRange-hint`,
  `severityWeight`) [cm-lint]. The playground's lint gutter
  (`lintGutter()` in `editor-entry.js`) shows them.
- `lsp-client` copies only range, severity and message into CodeMirror's
  diagnostic; it drops `tags` [cm-lsp]. So "unnecessary" fading needs the
  playground's own handler: `editor-entry.js` already intercepts
  `publishDiagnostics`, and can add a `markClass` (which `@codemirror/lint`
  diagnostics support) for tagged ones. A small playground ticket (L6).
- Code actions: the playground's `Mod-.` already asks the server for
  `textDocument/codeAction` (`editor-entry.js`, `codeAction`), so lint
  fixes appear there with no new protocol. The playground has no Problems
  panel, so the warning/hint split shows only as the two underline styles
  and the lint panel's order.

## 3. Fixes

### 3.1 An exact edit per fixable lint

A fix is what `crates/driver/src/fixes.rs` already calls a `Fix`: a title,
non-overlapping text edits of the diagnostic's file, and an applicability.
Lints add their fixes there, keyed by code, so `check`'s `try:` lines,
`check --index`'s `fixes`, the editor's code actions and `lint --fix` all
make the same edit (D3646). The edit is minimal (the clause, the call); the
declarations it touches are then formatted (§3.4).

### 3.2 Safety classes

A fix must keep the program's meaning. How strongly that can be checked
depends on the fix, so each fixable lint declares one class, and the class
picks the promise the trial check holds it to. The trial check is the one
`stitchwort rename` uses (`crates/driver/src/live/trial.rs`,
docs/proposals/refactoring.md §3.1): apply the edits, recheck the edited
namespaces and their dependents, compare diagnostics and declaration hashes
with a `Promise`.

| Class | What it means | Promise | `lint --fix` | Editor |
|---|---|---|---|---|
| **same term** | another spelling of the same core term: a clause lambda for `x => match x with …`, a named argument for a positional literal, `then byComputing` dropped | `Promise::SameMeaning`: every declaration keeps its hash | yes | quickfix, preferred |
| **same statement** | changes only proofs: joining two `rewrite`s, dropping an unused `facts` item, moving `∀` before the colon | `Promise::SameStatement` or `ProofsOnly` (exist) | yes | quickfix, preferred |
| **convertible** | a new term, definitionally equal to the old: `xs.toSet` for `Set.fromList xs` (`List.toSet` unfolds to it), `o.map f` for the `match` it unfolds to | new `Promise::Convertible`: each edited definition's old and new bodies are convertible (the scratch `theorem _: old = new := byComputing` of refactoring.md §3.2), its type unchanged, no new diagnostics anywhere; hashes may move through the edited declarations | yes, except in a theorem's statement | quickfix |
| **proved equal** | the same function by a theorem, not by conversion: `xs.isEmpty` for `xs.length == 0`, `b` for `b == True`, `insertNew` for contains-then-insert | the fix names the std theorem that justifies it (`Set.insertNewNone`/`Set.insertNewSome`); trial: no new diagnostics anywhere; proofs about the edited declaration may need changing, which the trial catches as new errors and refuses | only with `--fix=NAME` | rewrite, not preferred, title ends "(check the result)" |

Rules that hold for every class:

- **`--fix` edits a statement only with a same-term fix** (D3814, 30 Nov
  2026: the trial proves every hash kept, so the statement means what it
  did; `theorem-binders` is also applied). A lint of another class that
  fires inside a theorem's statement offers its fix in the editor only: a
  statement is what a proof promises, and a rewrite that is not the same
  term changes what callers see and, by the hash chain, every dependant's
  hash.
- **Untouched declarations keep their hashes** under every class but
  convertible and proved equal, where only the edited declarations and
  those that mention them may move. Any other hash that moves is a bug in
  the lint (reported, exit 1, as `sweep` does).
- **Refusal is per fix.** As in `stitchwort sweep theorem-binders`, a fix
  the trial refuses is left out and listed, and the rest are tried again,
  up to a fixed number of rounds. `--dry-run` prints the edits and the
  trial's verdict without writing.
- **In the editor**, a same-term or same-statement fix is applied as the
  edit it is (the class is tested per lint, §7, so the editor needn't run
  a trial for each lightbulb); a convertible or proved-equal fix is applied
  through a server command that runs the trial first and says what it
  found, as the editor's rename does.

*As built in L1 (SW-5066):* `stitchwort_driver::lint_fix` tries the
classes in turn, each on the project the one before left. Same statement
uses `Promise::ProofsOnly`; convertible is `Promise::Convertible`, which
asks the kernel's conversion of the old and new bodies directly (the check
the scratch `theorem _: old = new := byComputing` would make; the old body
has no name once the project is re-checked, so its ids are read by name)
and compares the types outside proof positions; proved equal is
`Promise::NoNewDiagnostics`. A problem no fix's declaration accounts for (a
theorem about a declaration a convertible or proved-equal fix changed)
makes the class's fixes go one at a time, so each problem has a fix to
blame; for the first two classes it is a bug in a lint, and nothing is
written. `--fix` alone takes only warning- and error-level lints; hints
need `--fix=NAME`. The editor's command is `stitchwort.lintFix`. Fixes that
overlap (a lambda inside another) are applied outer first and the inner
found again in the next round.

### 3.3 Proved tools

`tools/fmt` is a proved tool, and D3688 forbids making it accept less. A
fix of the first two classes keeps every hash, so it cannot change what the
tool accepts, and its acceptance theorems are untouched. A convertible fix
changes a definition's term but not its value, and `--fix` never edits a
statement, so the acceptance theorems' statements are the same up to
conversion; their hashes move, which is churn, not a narrowing. A
proved-equal fix is applied only on request, one lint at a time, and the
trial refuses it if a proof breaks. Beyond that, `tools/fmt`'s config lists
its must-accept files and acceptance theorems under `lint: exclude:` (§4),
so no fix ever touches them (CLAUDE.md: "never edit an acceptance theorem
or a must-accept test file").

### 3.4 The formatters

A fix's edit is followed by formatting the declarations it touched with the
Rust formatter (as `sweep` and the theorem-binder quick fix do), so a fix
never leaves layout the formatter would change. The two formatters behave
the same, so the self-hosted one agrees. Two rules keep it that way:

- **Lints are never formatter rewrites.** The formatter's tidy passes stay
  what they are. Turning a lint into a formatter rewrite would need the
  rewrite in both formatters and a proof in `tools/fmt` that it keeps the
  program; a lint's fix is checked by the trial instead.
- **A fix writes only constructs both formatters handle where the fix
  lands.** The clause lambdas are in the self-hosted formatter's grammar
  (`tools/fmt/src/Syntax/ParseWalkMatch.sw` and others name them); a lint
  whose fix introduces a construct outside a slice's grammar is listed in
  its entry, and stage L1's test formats a fixed file with both.
  *Found in L1 (SW-5066):* the self-hosted parser reads clause lambdas, but
  the formatter's slices don't take them yet: its executable (built 27 Nov)
  refuses `match |` and `matches |` ("outside slice 6a"), so a file the
  clause-lambda lints fixed is refused by it, never formatted differently.
  The fixed file of L1's test (`crates/fmt/tests/it/golden/
  lint-fix-clause-lambdas.after.sw`) is a golden of the Rust formatter, so
  `task fmt:twin` compares the self-hosted one on it once its slices reach
  clause lambdas.

## 4. Naming and config

**Names.** A lint has a kebab-case name, `match-some`, and the diagnostic
code `L-MATCH-SOME`. The `L-` marks that its level is configurable and that
it is a matter of style, not meaning; a `W-` code would then mean "a
checker warning, always a warning" (D3787). Names say what is suggested,
not what is wrong: `to-set`, not `set-from-list`.

**Config** in `stitchwort.yaml`, beside `check: open-goals:`:

```yaml
lint:
  levels:
    named-arguments: off       # error | warning | hint | off
    to-set: error
  exclude:                     # files no lint reports on or fixes
    - src/Fmt/Tests/MustAccept1.sw
```

An unknown lint name is an error when the project loads, with the nearest
name, so a typo doesn't silently leave a lint on. Std has its own table in
the binary (§1.3).

**Per declaration**: `@[allow "match-some"]` above a `def`, `theorem` or
`test`, in the attribute syntax that exists (`@[js.tag "type"]`); several
names are `@[allow "a" "b"]`. It is needed: some sites are deliberate (a
lemma about `Set.fromList` must say `Set.fromList`; a test of
`List.length` writes `length == 0` on purpose), and without a local
switch the only way out is turning the lint off for the project. An
`@[allow]` naming a lint that doesn't fire there is itself a hint
(`L-ALLOW-UNUSED`), so stale allows get cleaned up. No allow inside an
expression: a declaration is small enough.

**Where a lint looks.** Each lint says which code it covers: program code,
tests, proofs, statements. `named-arguments` skips proofs (lemma arguments
are positional by nature); `to-set` skips the file that defines
`List.toSet` and the lemmas relating it to `Set.fromList`, by the general
rule that a lint never fires in the file that defines what it suggests.

## 5. The first ten lints

Counts are **estimates by grep** over `aoc/src`, `crates/elab/src/std` and
`tools/fmt/src` at `ba4e4bec9` (`games/rogue` had none), with regular
expressions that over- and under-count (they can't see types or resolve
names); the script is in the SW-5064 lane's scratch folder. They say how
noisy a lint would be on day one, not how many fixes would pass.

### 1. `match-some` (warning, fixable, same term)

```
lines.filterMap (line => match line with      -- before
  | Corrupted illegal => Some illegal
  | _ => None)
lines.filterMap (match some | Corrupted illegal => illegal)   -- after
```

**Detects** a lambda whose body is a `match` on its only parameter (or on
all its parameters, in order), not used elsewhere in the body, whose arms
all give `Some e` except a last `_ => None` (or `None` arms covering what's
left). The fix drops the parameter, the `with`, each `Some` and the last
arm; the clause lambda is the same term (docs/syntax.md, "Clause lambdas":
"each is a lambda over an ordinary `match`"). **Count:** about 0 in `aoc/`,
std and `tools/fmt` (the form was swept by hand; `x => match x with` occurs
7 times in all, none of this shape). Worth having for new code: it is the
first rule Matt named.

### 2. `match-lambda` (warning, fixable, same term)

```
operators.any (op => match op with | Add => last <= target | Multiply => last * 2 <= target)
operators.any (match | Add => last <= target | Multiply => last * 2 <= target)
```

**Detects** the same lambda-over-`match` with any arms (not of the
`match-some` or `matches` shape). **Count:** about 7 (1 in `aoc/`, 6 in
std).

### 3. `matches` (warning, fixable, same term)

```
xs.filter (x => match x with | [_, 'x', .._] => True | _ => False)
xs.filter (matches | [_, 'x', .._])
```

**Detects** a lambda-over-`match` whose last arm is `_ => False` and whose
other results are `Bool`s (`=> True` is dropped). Also `Some _ => True |
None => False` and its mirror, whose fix is `.isSome` (convertible).
**Count:** 0 lambdas; 3 `Some _ => True` in std.

### 4. `to-set` (warning, fixable, convertible)

```
let present: (Set.fromList window.numbers).contains (number - a) = True := …
let present: window.numbers.toSet.contains (number - a) = True := …
```

**Detects** `Set.fromList xs` and `Map.fromList xs` where `xs` is not a list
literal (`Set.fromList [3, 1, 2]` reads as a set literal and is left
alone); the fix is `xs.toSet` / `xs.toMap`, which unfold to them
(`List.toSet` in `Set/Set.sw`, `List.toMap` in `Map/Map.sw`). Statements
get the editor fix only (§3.2). **Count:** about 32 (26 `Set.fromList` not
on a literal plus 6 `Map.fromList` in `aoc/`, before skipping statements);
std has 13 and 41, nearly all in `Set` and `Map`'s own files, which are
skipped.

### 5. `insert-new` (hint, fixable, proved equal)

```
if Set.contains seen x then List.uniqueLoop seen acc xs else List.uniqueLoop (Set.insert seen x) [x, ..acc] xs
match seen.insertNew x with
  | None => List.uniqueLoop seen acc xs
  | Some seen => List.uniqueLoop seen [x, ..acc] xs
```

**Detects** `if s.contains k then a else b` where `b` mentions `s.insert k`
(same `s` and `k`) and `a` doesn't, on a `Set`. The fix is D3783's
`Set.insertNew`, justified by `Set.insertNewNone` and `Set.insertNewSome`.
A hint, because the `if` is sometimes the clearer reading and proofs about
the function case on `contains`. **Count:** about 5 in std
(`List/Distinct.sw` twice, `Graph/Search.sw`, …), 2 to 4 in `aoc/` (the
search frontiers of 2024 days 12 and 21; multi-line forms the grep misses).

### 6. `conjunction-record` (hint, not fixable)

```
theorem found …: k < n ∧ p (s.at k) ∧ (∀ j => j < k → ¬p (s.at j)) ∧ s.at k ≠ none
… found.right.right.right …
```

**Detects** a theorem whose conclusion joins four or more facts with `∧`
(D3782: past three, conclude a proposition record with a name for each
fact), reported at the statement; and at a use, a take-apart three deep or
more (`.right.right.left`, `.right.right.right`) of such a theorem,
reported there and pointing at the statement. Not fixable: the record and
its field names are the author's. **Count:** `.right.right`, `.right.left`
or `.left.right` occurs about 160 times (62 `aoc/`, 27 std, 68
`tools/fmt`); the theorems behind them are fewer, perhaps a few dozen.

### 7. `named-arguments` (hint, fixable, same term)

```
let fields := constructorParts (here.left + 1) modes name False False []
let fields := constructorParts (here.left + 1) modes name (withDefaults := False) (braced := False) []
```

**Detects** a call to a definition (not a constructor, not in a proof) with
two or more arguments that are `Nat`, `Int` or `Bool` literals, passed
positionally (CLAUDE.md: "Where a call passes several numbers or booleans,
name them"). The fix writes the callee's parameter names. A hint: some
calls read fine (`Grid.at 0 0`). **Count:** two boolean literals in a row
alone occur about 370 times (357 in `tools/fmt`, 9 `aoc/`, 3 std); with
numbers, more. This is the noisiest lint, and a reason hints don't go to
Problems.

### 8. `option-map` (hint, fixable, convertible)

```
match instruction.repaired with
  | None => None
  | Some fixed => Some (code.run fixed)
instruction.repaired.map (fixed => code.run fixed)
```

**Detects** a `match` on an `Option` with arms `None => None` and `Some x
=> Some e` (fix: `.map`) or `Some x => e` with `e` an `Option` (fix:
`.flatMap`); `Option.map` and `Option.flatMap` are defined by exactly those
arms (`Option/Option.sw`). A hint: two nested ones may read better as
`match`es, and a proof that cases on the value may be easier with the
`match`. **Count:** `None => None` occurs about 90 times (44 `aoc/`, 7 std,
40 `tools/fmt`); perhaps a third have the `map` or `flatMap` shape (the
rest have other work in the `Some` arm, or a `None` that isn't last).

### 9. `bool-compare` (warning, fixable, proved equal)

```
if done == True then …          if done then …
if c then True else False       c
if c then False else True       not c
```

**Detects** `b == True`, `b == False` on `Bool` (not `= True`, the
proposition, which statements need), and an `if` whose branches are the two
`Bool` literals. **Count:** about 22 `== True`/`== False` (7 `aoc/`, 15
std, many in tests that may be deliberate) and 0 literal-branch `if`s.

### 10. `is-empty` (warning, fixable, proved equal)

```
if xs.length == 0 then …        if xs.isEmpty then …
```

**Detects** `List.length xs == 0` (and `!= 0`, `> 0`, `0 <`), whose fix is
`xs.isEmpty` or `!xs.isEmpty`: constant time, not a walk of the list.
**Count:** about 13 (4 `aoc/`, 3 std, 6 `tools/fmt`).

### More candidates, not in the first ten

- `prop-operators`: `And p q` for `p ∧ q` in a proposition (same term).
  The grep finds 30, but they are the 2024 day 24 gates and comments; real
  uses are about 0, so it can wait.
- `list-patterns`: `Cons x xs` for `[x, ..xs]` in a pattern (same term), 2
  in `tools/fmt`.
- `sum`: `foldLeft 0 (acc x => acc + x)` for `.sum` (convertible for
  `Nat`), 1 in std.
- `filter-match`: `.filter (matches | P _) |> .map (match | P x => x)` for
  `.filterMap (match some | P x => x)`; the grep's 32 `filter … map`
  chains are mostly plain predicates, where fusing doesn't read better.
- `dot-chain`: `(f x).g` nested brackets for a pipe or dot chain. Judgement
  heavy; a hint at most, later.

## 6. The existing `W-` warnings

Two kinds. A **style** warning says the code means what it says but has a
better spelling: it becomes a lint (renamed `L-`, a level, an allow, and
its fix joins `--fix`). A **meaning** warning says the code probably isn't
what was meant, or that the checker did something the author should know:
it stays a checker diagnostic, `W-`, always shown, not configurable,
because turning it off hides a likely bug. Both keep being computed where
they are today.

| Code | Becomes | Why |
|---|---|---|
| `W-ARROW-FORALL` | `L-FORALL-ARROW` (warning) | style; fix exists (same term) |
| `W-THEOREM-FORALL` | `L-THEOREM-BINDERS` (warning) | style; fix exists (same statement) |
| `W-REWRITE-THEN-COMPUTING`, `W-REWRITE-THEN-REWRITE` | `L-REWRITE-THEN-COMPUTING`, `L-REWRITE-JOIN` (warning) | style; fixes exist (same term) |
| `W-REWRITE-GUARD-REFINED` | `L-REWRITE-UNNEEDED` (warning, unnecessary tag) | a step that does nothing; fix exists (same statement) |
| `W-PROOF-CHAIN` | `L-PROOF-CHAIN` (hint) | suggests `calc`; situational |
| `W-RECEIVER-NOT-FIRST` | `L-RECEIVER-FIRST` (warning; error in std) | an API convention |
| `W-IMPORT-TWICE` | `L-IMPORT-TWICE` (warning, unnecessary tag) | harmless duplication; fix: delete it |
| `W-DECREASING-UNUSED` | `L-DECREASING-UNUSED` (warning, unnecessary tag) | redundant annotation; fix: delete it |
| `W-FACTS-UNUSED`, `W-WALK-UNUSED-ITEM`, `W-REWRITE-REPEATEDLY-UNUSED` | `L-FACTS-UNUSED`, `L-WALK-UNUSED`, `L-REWRITE-UNUSED` (warning, unnecessary tag) | unused items in a proof; fix: drop the item (same statement) |
| `W-UNREACHABLE`, `W-REDUNDANT` | stay | an arm that never runs is usually a mistake in the patterns |
| `W-MATCH-TOTAL` | stays, gains a fix (`match some` to `match`, `filterMap` to `map`) | a `match some` that never drops anything says something false about the code |
| `W-NO-EFFECT`, `W-NO-VALUES`, `W-CTOR-HIDES`, `W-LAMBDA-SHADOW`, `W-RECORD-ARGUMENT`, `W-RANGE-IN-BRACKETS` | stay | each flags code that likely doesn't mean what it looks like |
| `W-DECISION-TEST` | stays | an instance deciding a proposition by another test |
| `W-DOC-LINK`, `W-MODULE-NAME` | stay | broken links and misplaced files; project structure, not style |
| `W-DECREASING-UNFOLD`, `W-MATCH-NOT-FOUND`, `W-MATCH-UNCONFIRMED`, `W-REWRITE-UNCONFIRMED`, `W-REWRITE-NO-RULES`, `W-REWRITE-REPEATEDLY-UNSTATED`, `W-AFTER-SYNTAX-ERROR` | stay | report what the checker did or couldn't do |

`W-RANGE-IN-BRACKETS` is borderline: `[0 ..< n]` is legal, but it is a list
holding a list, which is almost never meant. It stays.

## 7. Stages

Times are agent time, estimated from similar past lanes (a checker feature
across `syntax`, `elab`, `driver`, `cli` and `lsp`, such as SW-3550's fixes
as data); the median lane runs at about a third of its estimate.

| Stage | Ticket | Model | Estimate | What |
|---|---|---|---|---|
| L0 | SW-5065, **done** | Opus | 90 min | The framework: a lint registry (name, code, default level, class, where it looks), `Severity::Hint` in `crates/syntax`, `lint:` in `stitchwort.yaml` (levels, exclude), `@[allow]` and `L-ALLOW-UNUSED`, levels applied at report time with the cache unchanged, `check`'s summary line, `stitchwort lint` (report only, exit status), the LSP's severity 4 and kinds; the three clause-lambda lints with their fixes; a cost measurement on one AoC day and one std namespace; guide and `docs/syntax.md` |
| L1 | SW-5066, **done** | Opus | 75 min | `lint --fix`, `--fix=NAME`, `--dry-run`, `--json`: the trial per class, `Promise::Convertible` (the scratch convertibility theorem), rounds of refusal as in `sweep`, formatting of the touched declarations; the editor's trial command for the last two classes; a test per class that a fix keeps the promised hashes, and one that a fixed file formats the same with both formatters |
| L2 | SW-5067, **done** | Sonnet | 40 min | The style `W-` codes of §6 become `L-` lints (renamed codes, tests and docs updated, std's hard-wired list as its level table); `W-MATCH-TOTAL`'s fix |
| L3 | SW-5068, **done** | Sonnet | 60 min | Lints 4, 8, 9, 10 (`to-set`, `option-map`, `bool-compare`, `is-empty`), with fixes. *As built:* the checker records the definition each dot call found and which `if` conditions are `Bool`s (`LintFacts`), the lints read them; `Bool.beqTrue`, `Bool.beqFalse`, `Bool.ifTrueElseFalse`, `Bool.ifFalseElseTrue` and `List.lengthEqZeroIsEmpty` are the new std theorems the proved-equal fixes name. `Promise::Convertible` can't compare a body with a `case`, so it refuses it (`option-map`'s fix always; `to-set`'s inside a `match`): to be fixed by registering the old body as a scratch definition. `xs.length != 0` and `0 < xs.length` are not yet found (a proposition, not a `Bool`, outside an `if`) |
| L4 | SW-5069, **done** | Sonnet | 60 min | Lints 5, 6, 7 (`insert-new`, `conjunction-record`, `named-arguments`) |
| L5 | new | Sonnet | 45 min | Sweep: `lint --fix` namespace by namespace over `aoc/`, std, `tools/fmt` and the roguelike, reviewed; `@[allow]` where a site is deliberate. Per-namespace checks only; the whole-project checks are the verifier's and Overmind's |
| L6 | SW-5071, **done** | Sonnet | 30 min | Playground: the unnecessary tag as a `markClass`, hint styling checked; VS Code: `source.fixAll.stitchwort`; a feature-tour page if Matt wants one |

*As built in L6 (SW-5071):* `source.fixAll.stitchwort` is offered in the
server's `codeAction` answer, alone when the client's `only` asks for it
(`source`, `source.fixAll` or the kind itself, as `editor.codeActionsOnSave`
does), else beside the other actions. It collects the same-term fix of each
diagnostic the client sends (VS Code sends the file's, for a save), leaving
out hashes-moving classes (same-statement, convertible, proved-equal: they
keep their own action or `lint --fix`) and any fix whose edits overlap an
earlier one. The playground sets `markClass: "cm-lintRange-unnecessary"` on
tagged diagnostics after the client's own publish handler (`fadeUnnecessary`,
`web/editor/src/editor-entry.js`), and `serverCheck` in `web/index.html` no
longer counts a hint (severity 4) as an error. Not seen in a browser; the
browser tests were not run.

*As built in L2 (SW-5067):* the twelve codes of §6 are registered with the
levels and classes of the table; the ones with no fix of their own yet
(`proof-chain`, `receiver-first`, `import-twice`, `decreasing-unused`,
`facts-unused`, `walk-unused`, `rewrite-unused`) are registered with class
"none". `@[allow]` is applied per declaration over everything its checking
reports (`Elaborator::apply_allows`), and for `theorem-binders` by the driver
where it finds the warning. Std's level table is `lint::STD_LEVELS`
(`receiver-first` is an error); lints are not otherwise switched on in std
until L5, so std's findings are the renamed codes only, as before.
*Since SW-8509* there is no such table: a lint in a library file is a warning
that `check --std` and `lint --std` print and `warning_pins.tsv` keeps out, and
the file still loads.
`theorem-binders` is the one fix `--fix` applies inside a statement (it
keeps the statement). `W-MATCH-TOTAL`'s fix, an editor and `--index` fix of
class "check", covers `filterMap (match some | …)` only.

L0 and L1 are core checker and driver work, hence Opus; the lints after
them are patterns over a framework, hence Sonnet. L3 and L4 can run
side by side; L5 waits for them.

## 8. Decisions for Matt

**D3786: lints run in the checker, and warning-level ones show in `check`
and Problems.** *The problem:* a lint that only `stitchwort lint` shows is
seen by nobody who doesn't run it, and agents run `check`; but a lint
shown everywhere has to be right nearly always, or it's noise. *The
change:* lints run inside the checker on each checked declaration (they
need its names and types); warning-level ones are printed by `check` and
listed in VS Code's Problems, hint-level ones appear only as a faint mark
and a lightbulb in the editor and playground and in `stitchwort lint`'s
report, with a count in `check`'s summary line. `check`'s exit status is
unchanged; `lint` fails on any warning. *What it should do:* the house
rules get enforced as agents write code, without a separate step; on day
one, estimated 40 to 80 warnings across the repo (§5) until stage L5's
sweep, and none after it. Cost estimated under 2% of check time, measured
in L0. **Recommendation: yes.**

**D3787: lint codes are `L-NAME`, and the style `W-` warnings become
lints.** *The problem:* today's `W-` codes are fixed warnings; lints have
a level set per project, so a code that says "warning" could be shown as a
hint or an error, and the style warnings already in the checker (`∀`
style, `rewrite … then`, unused proof items) can't be turned off or
allowed. *The change:* lints get `L-` codes and kebab-case names
(`L-MATCH-SOME`, `match-some` in `stitchwort.yaml` and in `@[allow
"match-some"]`); twelve of today's `W-` warnings, the style ones, are
renamed to `L-` and become configurable; the meaning ones (`W-UNREACHABLE`,
`W-REDUNDANT`, `W-NO-EFFECT`, …) stay `W-` and always show (§6). *What it
should do:* one scheme a reader can learn: `E-` is an error, `W-` a likely
mistake, `L-` a suggestion with a fix; renamed codes churn tests and docs
once (migration cost doesn't count, D2303). **Recommendation: yes.**

## 9. Sources

- [lsp] Language Server Protocol Specification 3.17,
  <https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/>,
  read 28 Nov 2026: `DiagnosticSeverity`, `DiagnosticTag` (since 3.15.0),
  `CodeActionKind` (`QuickFix`, `RefactorRewrite`, `Source`,
  `SourceFixAll` since 3.17.0), `CodeAction.isPreferred` (since 3.15.0),
  `CodeActionContext.triggerKind` and `CodeActionTriggerKind` (since
  3.17.0).
- [vscode.d.ts] `src/vscode-dts/vscode.d.ts` on VS Code's `main`,
  <https://github.com/microsoft/vscode/blob/main/src/vscode-dts/vscode.d.ts>,
  read 28 Nov 2026: `DiagnosticSeverity` docs, `DiagnosticTag.Unnecessary`
  (`editorUnnecessaryCode.opacity`).
- [markersView] `src/vs/workbench/contrib/markers/browser/markersView.ts`
  on VS Code's `main`, read 28 Nov 2026: the Problems view reads markers of
  severities Error, Warning and Info only. `editorColorRegistry.ts`:
  `editorHint.foreground`, "Foreground color of hint squigglies in the
  editor".
- [cm-lsp] `@codemirror/lsp-client` 6.3.0, `dist/index.js`, as installed in
  `web/editor/node_modules`: `toSeverity`, `serverDiagnostics`.
- [cm-lint] `@codemirror/lint` 6.9.7, `dist/index.js` and `index.d.ts`, as
  installed: severities, hint styles, `markClass`.
- Not verified: that VS Code shows a lightbulb for code actions returned
  where no diagnostic is (§2.2, marked inferred), and how exactly a hint
  squiggle is drawn (a few dots, by common description).
