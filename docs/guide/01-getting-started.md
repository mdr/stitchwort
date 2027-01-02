# 1. Getting started

## Installing

Stitchwort is written in Rust, and its development tools come from a Nix flake. In a checkout of the repository:

```sh
nix build                       # the command-line tool, as result/bin/stitchwort
nix run . -- check hello.sw     # or run it without installing

nix develop                     # a shell with cargo, node and the rest
task build   # target/release/stitchwort, with native code and its runtime library
```

Put `result/bin` or `target/release` on your `PATH`. The rest of this guide calls the command `stitchwort`.

## A first program

A program is a `.sw` file with a `main` function. This one reads names, one per line, and greets each:

<!-- snippet: hello.sw -->
```stitchwort
-- Chapter 1: a first program. Run it with
--   stitchwort run hello.sw < hello.input
import Std (IO, List, Text)

def main(): {IO} () :=
  let names := IO.readAllLines()
  names.map (name => IO.print (greeting name))
  IO.print "Greeted ${names.length} people"

def greeting (name: Text): Text := "Hello, ${name}!"

test "greeting" := greeting "Ada" == "Hello, Ada!"
```

A few things to notice, all explained in later chapters:

- `def` introduces a definition. Parameters and the result have types after a colon, as in Scala and TypeScript.
- `main`'s type is `{IO} ()`: it returns nothing interesting (`()`, the unit value), and it may perform the `IO` ability, which reads input and prints. A function that doesn't say `{IO}` can't print. Effects are part of the type ([chapter 8](08-abilities.md)).
- The body of `main` is a block: each line runs in order, `let` names a value, and the last line is the result.
- `"Hello, ${name}!"` inserts a value into text.
- `test` declares a test, which `stitchwort test` runs; running the program doesn't.
- `main` is the name for a program's entry point and nothing else: give a helper or a value that a test checks a name that says what it is.
- `stitchwort run hello.sw` runs the file's `main`. `main` is a convention, not a keyword: in a project, `stitchwort run Shop.report` runs any function of that name whose type is `() -> {IO} ()` (or the same with `Fail` and `Partial`, or no abilities at all), and a function of any other type is refused with `E-RUN-TYPE` ([projects](../projects.md#running-and-testing)).
- `main` comes before `greeting`. Declarations can be in any order.

Run it with input from a file:

<!-- output: run hello.sw < hello.input -->
```text
Hello, Ada!
Hello, Grace!
Greeted 2 people
```

## The command

| Command | What it does |
|---|---|
| `stitchwort check FILE` | Type-checks the file (and its theorems), and prints nothing if all is well. |
| `stitchwort test FILE` | Checks the file, then runs its tests. Results are cached: a test runs again only when something it depends on changes. |
| `stitchwort run FILE` | Checks the file, then runs its `main` on the fast runtime, with standard input and output. `--reference` runs it on the type checker's own evaluator, and `--js` compiles it to JavaScript and runs it with Node ([chapter 11](11-running-and-shipping.md)). |
| `stitchwort fmt FILE…` | Formats files in place, in the house style. `--check` only lists the files that would change. A folder is searched recursively, but hidden folders and symlinked folders are skipped. |
| `stitchwort axioms FILE NAME...` | Lists the axioms a theorem or definition depends on ([chapter 10](10-proofs.md)). |
| `stitchwort audit FILE` | Checks that the file's theorems can be trusted: no axiom beyond those allowed, nothing unfinished, and hypotheses some input satisfies ([syntax.md](../syntax.md#auditing-theorems-stitchwort-audit)). For a file with a `main` it also says what the program can touch outside itself, and which definitions the runtime runs as its own code (`--trust` explains each). |
| `stitchwort search QUERY` | Searches the library's and the project's theorems and definitions by the shape of their type; `--at FILE:LINE` lists what closes a `?` there. The first search in a folder checks the whole library, which takes a few minutes; it says so, and later ones take seconds. So run one early, before you need the answer. A query in quotes, `'"next page"'`, also finds those words in the docs ([syntax.md](../syntax.md#lemma-search-stitchwort-search)). |
| `stitchwort doc NAME` | What a declaration does: its header, doc comment, examples and theorems about it ([syntax.md](../syntax.md#doc-comments)). |
| `stitchwort eval FILE EXPR` | Evaluates an expression in the context of a file. |
| `stitchwort repl [FILE]` | An interactive session. |
| `stitchwort build FILE` | Builds a standalone executable that runs the file's `main` ([chapter 11](11-running-and-shipping.md)). |
| `stitchwort build --js FILE -o DIR` | Writes an ES module and its TypeScript declarations for the file's `export`s. |
| `stitchwort build --timings FILE` | Builds as usual, then prints on standard error the time each phase took (loading and checking, lowering, code generation, linking or writing). Works with `--js` too. |
| `stitchwort lsp` | The language server, for editors. |

`stitchwort version` prints the version line, then `std: <path> (<how>)`, the directory the standard library was read from and how the lookup found it (`--std-dir`, `STITCHWORT_STD_DIR`, `installed` or `checkout`), and `std fingerprint: <hex>`, a BLAKE3 hash of its `.sw` files, so two binaries can be compared without guessing which copy each reads. `--json` prints the same as one JSON object. The `--version` flag still prints just the version line.

A syntax error doesn't hide the rest of the definition it is in. When a line runs out (`let a := n +`, with the operand still to type), the missing part is left as a gap and the lines after it are checked as usual, so a type error two lines further down is reported beside the syntax error. When the parser can't tell how a body goes on (a stray `)`, say), it skips the rest of that body. Either way nothing is reported about the gap or what uses it: no type mismatch for `a`, whose value is missing. The definition still has an error, so it is never admitted, and the declarations that use it are checked against its header, as for any declaration with an error ([chapter 9](09-testing.md)). A header that doesn't parse loses the whole declaration, as before (`examples/reject/recover-ran-out.sw`, `examples/reject/recover-body.sw`).

Each error and warning starts with a code such as `[E-TYPE-MISMATCH]`. `stitchwort explain E-TYPE-MISMATCH` says what the code means and shows an example that gives it, with the fixed version; `stitchwort explain --list` lists them all.

`check`, `test`, `run`, `axioms`, `audit`, `search`, `doc`, `eval` and `build` keep a cache in `.stitchwort/` (it writes its own `.gitignore`); `--no-cache` ignores it. The first of them also checks the parts of the standard library that your program uses, which can take a minute or two; it says how far it is, and keeps the result in `~/.cache/stitchwort/library` for [every folder](../projects.md#the-librarys-cache), so it happens once for each version of Stitchwort. After you update Stitchwort, `check --carry-over` also reuses what the earlier version checked, when the update didn't change the part that accepts proofs; it says how much it carried over, and a plain `check` checks it all again. `stitchwort run` exits with 0 on success, 1 if the program didn't check, and 2 if it failed while running.

Here are the tests of the program above:

<!-- output: test hello.sw -->
```text
  ✓ greeting  ran
1 test(s): 1 passed, 0 failed (0 from the cache)
```

Run `test` again without changing anything and each test says `cached` instead of `ran`. Tests are cached by the content of what they depend on, not by file times, so editing a comment or renaming a local variable doesn't rerun anything, and changing a function reruns exactly the tests that use it.

The REPL evaluates expressions in the context of a file (a file of a [project](#projects), found from the file's folder, is loaded as its namespace in the project, so its imports resolve, and its names are in scope), and prints each result with its type. `:t` prints the expression with its type, without evaluating it, and `import` lines accumulate. Given these lines (from the file `values.sw` of [chapter 2](02-values-and-definitions.md)):

<!-- snippet: repl-session.txt -->
```text
double 21
summary "Ada" [3, 4]
:t describe
import Std (List)
0 ..< 4
```

it prints:

<!-- output: repl values.sw < repl-session.txt -->
```text
Stitchwort 0.1.0. Enter an expression to evaluate it, or a declaration (`def`, `theorem`, `type`, …) to add it to the session; `import Std (List)` to use a namespace's names, `:t expr` for its type, `:help`, `:q` to quit.
42: Nat
"Ada bought 2 items: [3, 4], costing 7": Text
describe: Nat → Text
[0, 1, 2, 3]: List Nat
```

The REPL also takes declarations: `def`, `theorem`, `type`, `interface`, `instance`, `ability` and `test`. They are added to the session, see the imports you have typed, and each prints what it declared with its type. A declaration that stops in the middle (after `:=`, say) asks for more lines with `...>`, and a blank line gives up. Declaring a name again replaces it for what you type from then on; definitions made earlier keep the one they used. A declaration that fails changes nothing, and a `theorem` with a `?` reports its open goal as `check` does. `:help` lists all of this.

Tab completes what you are typing. It offers the names in scope (the prelude's, the imports you have typed and the declarations you have added), the members after a dot (`[1, 2].` and Tab lists `length`, `map` and the rest, found from the type of what comes before the dot, and `List.` lists the namespace's), the namespaces after `import` and the names inside its brackets, and the `:` commands. It uses the same completion as the language server, so the two agree.

<!-- snippet: repl-declarations.txt -->
```text
def half (n: Nat): Nat := n / 2
half 10
def quarter (n: Nat): Nat :=
  half (half n)
quarter 40
def half (n: Nat): Nat := n / 3
half 30
quarter 40
```

prints:

<!-- output: repl < repl-declarations.txt -->
```text
Stitchwort 0.1.0. Enter an expression to evaluate it, or a declaration (`def`, `theorem`, `type`, …) to add it to the session; `import Std (List)` to use a namespace's names, `:t expr` for its type, `:help`, `:q` to quit.
half: Nat → Nat
5: Nat
quarter: Nat → Nat
10: Nat
half: Nat → Nat
10: Nat
10: Nat
```

An error in a one-line entry is shown as a caret under what you typed, with the message below it, rather than a box with the file name:

```text
sw> 1 + true
        ^^^^ not in scope
error[E-UNKNOWN-NAME]: unknown name `true`
```

On a terminal the REPL colours what you type and what it prints, and error messages are coloured too (`--color=auto|always|never`; `NO_COLOR` turns it off). The colours are [Catppuccin](https://github.com/catppuccin/catppuccin): Mocha on a dark background, Latte on a light one, and on Latte the paler colours are also bold so they stay readable. Which one is used is decided in this order: `--theme dark|light` or the environment variable `STITCHWORT_THEME=dark|light`; otherwise the terminal is asked for its background colour (only when stdin and stdout are terminals, waiting about 100 ms); otherwise `COLORFGBG`; otherwise dark. With `COLORTERM=truecolor` (or `24bit`) the exact colours are used, else the nearest of the 256-colour palette. Without colour the output is the same text with no escape codes.

## Projects

A single file can use only itself and the standard library. Anything larger is a **project**: a folder with a `stitchwort.yaml` that says where the source files are.

```
project/
  stitchwort.yaml        sources: [src]
  src/Shop/Shop.sw       namespace Shop
  src/Shop/Parse.sw      namespace Shop
  src/Shop/Report.sw     namespace Shop.Report
  src/Shop/Tests/Tests.sw namespace Shop.Tests
```

Every file in a project starts with a `namespace` line, and files with the same namespace form one namespace together. Folder and file names don't matter to the compiler; keeping folders in line with namespaces is a convention. [Chapter 6](06-namespaces-and-library.md) goes through this project.

Inside a project, commands take namespaces and full names instead of files, and find the project from the current folder upwards (or take `--project DIR`):

```sh
stitchwort check                       # the whole project
stitchwort check --only Shop.Proofs.total   # one theorem and what it uses (chapter 10)
stitchwort test Shop                   # Shop's tests, those of namespaces under it, and of what they use
stitchwort run Shop.Report.main        # a function, by its full name (any name, not only main)
stitchwort fmt                         # format every source file
```

`run` and `build` take any function whose type is `() → ()` with abilities among `IO`, `Fail` and `Partial`, whatever its name; `main` is only the one a file's `run` looks for. Running a function checks only its namespace and what it depends on. That's why tests and proofs usually live in namespaces of their own (`Shop.Tests`, `Aoc.Year2025.Day01.Proofs`): `stitchwort run` doesn't have to check them.

## The playground

The playground is a browser page with an editor, the compiler (built to WebAssembly), the feature tour and the Advent of Code project. It runs entirely in the browser. To use it locally:

```sh
./web/serve.sh          # builds it, then serves web/ at http://127.0.0.1:8000
                        # (PORT=9000 ./web/serve.sh for another port)
```

Its tabs check the code, run its tests (on a click of Run tests; cached results show at once), evaluate an expression, show the generated JavaScript and TypeScript, and run `main` with input you type.

In the browser, a namespace too deep for the engine's stack shows `E-RESOURCE`. The namespaces that import it aren't checked until it is edited, and each says so on its `import`.

Press F2 on a name to rename it (see "Editor support" below); a prompt above the editor asks for the new name and offers "Rename anyway" when the check finds problems. Put the cursor on a `?` and a panel under the editor shows the goal there: what has to go in its place, and the names in scope, as VS Code's goals panel does. **Share** copies a link that carries the program itself in its address (compressed, nothing is stored on a server); opening it shows that program and leaves your own saved work alone until you edit it. For an Advent of Code day, Share links to the day.

## Editor support

`editors/vscode/` is a VS Code extension: syntax colouring, and a client for `stitchwort lsp`. Install it with `./editors/vscode/install.sh`, and make sure `stitchwort` is on your `PATH` (or set `stitchwort.path`). The language server gives:

- errors and warnings as you type, for single files and whole projects;
- hover: a name's type, full name and doc comment, a `?`'s goal, a short hint of what a proof keyword such as `rewrite` or `arithmetic` does, or (in VS Code, with a selection) the type of the selected expression;
- go to definition and find references, including into the standard library, whose files open read-only; an `include "path"` string is a link that opens the included file;
- the outline and workspace symbols;
- completion of parameter names after `(` or `[` in a call (`clampTo (` offers `low`, `high` and `value`);
- completion of names: the local variables in scope, then the namespace's own declarations, then what the imports and the prelude bring, each with its kind and type, also while the declaration you are typing doesn't parse; after a `.` the functions the value before it can go into (`xs.` on a list offers `length`, `map`, …, and your own `Shape.area` on a `Shape`) or a namespace's members (`List.`, `Std.`); and once two letters are typed, library names that need an import (`Ma` offers `Map`), which add the import when picked;
- signature help in a call's arguments: the function's parameters, with the one you are writing highlighted (a `(low := 1)` highlights `low`);
- a quick fix on an unknown name that needs an import (`Map` without `import Std (Map)`): "Add `import Std (Map)`" inserts it, into an existing `import Std (…)` line if there is one;
- a quick fix on a `match` that leaves cases out (`E-NONEXHAUSTIVE`): "Add the missing arms" adds one arm per missing case after the last arm, each with `?` as its body and variables named after the constructor's fields (`| Circle ref text => ?`, `| [x, ..xs] => ?`). When two or more of the missing cases bind no variables (`| Green`, `| Blue`), a second action, "Add the missing arms as one or-pattern", adds them as a single arm instead, `| Green | Blue | Black => ?`;
- "Split `x` into its cases", with the cursor on a variable in an arm's patterns: the arm becomes one arm per constructor of the variable's type (`| Some o => ?` on an `Option (Option Nat)` becomes `| Some None => ?` and `| Some (Some value) => ?`), for data types without indices. Each new arm keeps the right-hand side, and where that uses the variable, the use becomes the arm's pattern: `| n => n * 2` becomes `| Zero => Zero * 2` and `| Succ n1 => Succ n1 * 2`, and a record's `p.age` becomes `age`. A case that an earlier arm has already is left out. Where the pattern can't stand for the variable (`[].length` doesn't say what the list is of), the arm stays and its right-hand side becomes a `match` on the variable;
- "Split on `b`", with the cursor on a `?` (or on a parameter's name in the header): one action for each variable in scope whose type is a data type without indices (a hypothesis such as `h: andb b c = True` isn't offered). It replaces the `?` with `match b with` and an arm for each constructor, each with a `?` body and fields named as "Add the missing arms" names them. A case that can't happen is left out: with `h: xs.length = 2` in scope, splitting `xs` writes no arm for `[]`. When the `?` is a whole arm of a `match` (after splitting `b`, on `| True => ?`), splitting `c` adds `c` as a new column of that `match` (`| True, True => ?`, `| True, False => ?`, and `_` in the new column of the other arms) instead of nesting another one. When the arm already has the variable in its patterns, as a name (`| Paper, theirs => ?`), as a `_` in the column the `match` scrutinises it in (`| Scissors, _ => ?`), or inside a constructor (`| S n => ?`), the action splits that arm in place, as "Split `x` into its cases" does, rather than nesting a `match`. On a parameter's name when the body isn't a `?`, the body becomes `match b with` and each arm gets the body there was: a proof by `byComputing` that needs the cases of `b` is mended by it;
- both splits of code that is already written are made only if the file then has no new errors, and if they add no more than 40 lines. That takes a few checks of the file, so away from a `?` a split is worked out when you pick it, with a progress message; if it can't be made, a message says why ("Splitting `n` here gives a new error: E-TYPE-MISMATCH") and nothing changes. Editing the file meanwhile stops it. A variable whose type is known to have no cases (a function, a hypothesis) isn't offered one. The lightbulb doesn't show for these splits: ask for the actions with Ctrl+. or Cmd+. in VS Code;
- "Search for a proof", with the cursor on a `?` in a proof (whose expected type is a proposition, such as `a = b` or `p ∧ q`; not on a `?` in a program, whose expected type is data such as `Nat` or `List a`): the quick actions (Cmd+. or Ctrl+.) always answer at once, and this one runs a search for proofs that close the goal only when you pick it, with a progress message. If a simple proof closes the goal (`byComputing`, a hypothesis that is the goal, `byDecision`, `arithmetic`, `algebra`, or `cases` for an impossible hypothesis, tried in that order), it is the only one found. When the search finds exactly one proof, it replaces the `?` at once, with the cursor after it and a notice "Proved by `byComputing`" (undo restores the `?`). When it finds several, they are listed, best first (in VS Code a pick list; each shows the proof text), and the one you choose replaces the `?`. If none is found within the time limit, a message says "No proof found within 5 s". The search is stopped if you cancel it or edit the file meanwhile;
- **Search by Type** (VS Code: the command "Stitchwort: Search by Type…", which has no key until you bind one): type what you're looking for in `stitchwort search`'s syntax, `Nat -> List _ -> List _` or `"length"`, and the list updates a moment after you stop typing, best match first. Each row is the name, its type beside it, and the doc's first sentence with the namespace and file underneath. It searches what the file you're in can use: the library and, in a project, the namespaces the file uses, with your unsaved text, the names read as the file reads them. Enter writes the name at the cursor (over the selection, if any) and adds the `import` the file needs, as one edit that one undo takes back; the row's buttons go to the definition or copy `name : type`. Started on a `?`, the box starts with the goal (`⊢ …`), and the name replaces the `?`; with an expression selected, with its type; with other text selected, with that text. The quick actions on a `?` offer it too ("Search by type for this goal"), and so does the editor's menu on a selection. `stitchwort.typeSearch.live` off makes the list update only when you press Enter;
- the type of a `let` whose type you didn't write, shown after its name (`let total` becomes `total: Nat`), once something uses the variable; no other inlay hints;
- lint fixes: a warning's fix is a quick action (Cmd+. or Ctrl+.), a hint's a refactoring, and `source.fixAll.stitchwort` applies every same-term fix in the file at once (`"editor.codeActionsOnSave": { "source.fixAll.stitchwort": "explicit" }` in VS Code does so on save); the playground fades text a lint calls unnecessary;
- colours from what the checker resolved each name to: functions, types, constructors, variables, theorems and abilities, one colour per kind of name, whether it comes from your project or from std, and a qualified name like `List.length` coloured in two parts (VS Code: semantic highlighting, in your theme's own colours for functions, types and keywords; the playground also draws declarations in bold, which VS Code does not);
- formatting (Format Document and Format Selection);
- **renaming** (F2, also in the playground): put the cursor on a local, a hypothesis, a function, a theorem, a type, a constructor, a field, an ability's operation or a namespace, press F2, and type the new name; every use follows, in every file of the project, including `import` lines and the uses through dots, pipes and `rewrite`. The renamed project is checked before anything is changed. If the new name would cause an error or change what some declaration means (it captures another name, say), the rename is refused and the problems are listed. Choose **Rename anyway** to make the change regardless: the declarations whose meaning changed are marked with a warning, "meaning changed by rename: check this", until you next edit the file, and the new errors show as ordinary errors, for you to fix by hand. Renaming a constructor or a field changes what a derived `Show` prints, which the rename tells you; renaming a namespace also moves the files named after it. The standard library can't be renamed; `stitchwort rename` does the same from the command line;
- **run icons** above the declarations, in any `.sw` file (a single file outside a project too): "▶ Run test" above each `test`, "▶ Run tests" above the first when the file has several, and "▶ Run" above `main`. A test shows its result in a message, and a failure lists the two sides of its comparison in the Output panel and marks the line in the file. "▶ Run" starts `stitchwort run` in a terminal (in a project, on the file's `main` by its full name), so you can type input to it, and "Run with input file…" beside it asks for a file to give it as input. They use the same `stitchwort test` and `stitchwort run` you can type yourself; `stitchwort test FILE --only "name" --json` is the form with one test's result as JSON;
- **the Testing panel** (the flask icon) lists the tests of the files of a project, those under a `stitchwort.yaml`: run all of them, a file, or one test, and see a failure at its line, with the two sides. A result that came from the test cache is marked "cached". In a project, the run icons start a run there too, and keys rerun, run the project's tests or run them on every save ([chapter 9](09-testing.md#in-the-editor)). Files outside a project use the run icons instead;
- **goals**: each `?` in a proof shows what has to go there, and the command "Stitchwort: Show Goals" opens a panel that follows the cursor, showing the goal or expected type anywhere ([chapter 10](10-proofs.md)).

**Settings.** Each optional feature can be switched off in one place. In VS Code, search the settings for "Stitchwort": `stitchwort.inlayHints.letTypes` (the types after `let`s), `stitchwort.codeLens.run` (the run icons), `stitchwort.proofSearch.enabled` and `stitchwort.proofSearch.timeLimitMs` (whether "Search for a proof" is offered on a `?`, and how long a search may run), `stitchwort.semanticColours`, `stitchwort.typeSearch.live` (Search by Type's results as you type, or on Enter), `stitchwort.goals.openAutomatically` (open the Goals panel when a file with a `?` opens; off by default), and `stitchwort.startupWorkers` (when a project opens with nothing in its check cache, check it with this many workers side by side: `off`, `auto`, the default, or a number). Stitchwort files are formatted when you save them; set `"[stitchwort]": { "editor.formatOnSave": false }` to stop that. In the playground the ⚙ button beside Share opens a menu with the same switches (except the run icons, which the playground doesn't have), "Format on save" (Ctrl/Cmd+S) and the editor's font size; the choices are kept in your browser.
