# 9. Testing

## Tests

A test is a name and a condition that must hold:

<!-- snippet: testing.sw#basics -->
```stitchwort
def wordCount (line: Text): Nat := line.words.length

test "counts words" := wordCount "the quick brown fox" == 4
test "an empty line has none" := wordCount "" == 0
test "a proposition, decided" := wordCount "a b" < 3
test "several at once" := wordCount "a" == 1 ∧ wordCount "a b" == 2
```

The condition is a `Bool`, or a statement the compiler can decide, such as `wordCount "a b" < 3`. Tests live beside the code, are checked like any declaration, and run with `stitchwort test`. They can't take parameters or perform abilities: a test is a closed computation, so its result never changes unless the code does. A test may call `Partial` code ([chapter 7](07-recursion.md)); a test that never finishes is a bug, which you stop as you'd stop a program that hangs. Tests run only when you ask: `stitchwort test`, the playground's Run tests button, or the editor's run icons and Testing panel. The playground's Tests tab lists the tests when you open it, with the results it still has cached (a test it hasn't run says `not run`), and runs them only when you click Run tests. Clicking a test's name there opens its file, if it is another, and puts the caret on the test's line. Checking a file, in the terminal or as you type, never runs them.

A test whose code calls a function that is still `?`, or has a `?` in some of its branches (an exercise not yet written; open goals warn by default), still runs. If it gets to a `?`, it stops there and fails, naming the `?` and where it is: ``✗ … ran  (reached `?` at src/01-computing.sw:240:30 (`implies` isn't written yet))``. If it never gets to one, because the branches it takes are written, it passes or fails on its merits. So the tests for the cases you have written already pass while the others wait for their `?`. A test that only mentions a theorem with a `?` proof still runs, since proofs aren't part of what a test computes. Its line says what it assumes: ``✓ uses a proof  ran  (assuming `exercise`)``, with the first three unfinished declarations it relies on and then `and N more`. The editor's run icons and Testing panel and the playground's Tests tab report it the same way.

A declaration with an error somewhere else in the project doesn't stop the tests that don't use it. `stitchwort test` prints the errors, runs every test whose code uses only declarations that check, and exits 1. A test whose code calls a declaration with an error, directly or through what it calls, isn't run: it fails, its line says `not run` and which declaration: ``not run  (it uses `beats`, which has an error (src/01-computing.sw:44:3))``. A test that only mentions a broken theorem where a proof goes still runs: the theorem's statement stands in for it, as for a theorem whose proof is `?`, and proofs are erased when a test runs. A syntax error in a body counts the same, so a proof you are halfway through typing doesn't stop what cites it. Its line says what it assumed: ``✓ … ran  (assuming `paperBeatsRock`, which has an error (src/01-computing.sw:52:40))``, and so does a failed one. Its statement may be false, though, so a test whose code converts a value along such a proof (a cast with `J`) isn't run: ``not run  (it computes with a proof, and relies on `natIsBool`, which has an error (…))``. To notice that, a test that relies on an unproved statement runs on the type checker's own evaluator and not as native code, which can take many times as long; when one takes more than about a second, a note after the results says so and which declaration it waits for. The run still exits 1 while the error stands. A test with an error of its own fails too, as ``not run  (it has an error (src/01-computing.sw:50:9))``, so the number of tests doesn't change while you fix things. After the results, `stitchwort test` ends with a summary of the errors: which declarations have one, which rely on one, and which can't be checked until one is fixed. `--json` has an `errors` count beside `tests`. The editor's run icons and Testing panel, and the playground's Tests tab, do the same. This holds across namespaces too: a namespace that imports one with an error is checked, its tests run unless their code uses the broken declaration, and declarations that only refer to it are checked against its statement. Those that have to compute with it (an `rfl` about its result, say) wait, said once per file (`E-USES-FAILED`). A test through another declaration says so: ``not run  (it uses `quadBroken`, which depends on `broken`, which has an error (src/a.sw:5:29))``.

`stitchwort test FILE --only "counts words"` runs one test by its name. `--json` prints the results as one JSON object, which is what the editor reads. A file, a namespace or a project that has no tests is a failure, and so is one of several: a run that tested nothing never looks like a pass.

That's also why test results are cached by content. Each test's result is stored under a hash of the test and everything it depends on, so `stitchwort test` reruns a test only when something it uses has changed. Formatting, comments and renaming local variables change no hash.

A test can be a block, with `let`s before the condition:

<!-- snippet: testing.sw#block -->
```stitchwort
test "longest word" :=
  let words := "a tea pot of milk".words
  let longest := words.maxBy .length
  longest == Some "milk"
```

## In the editor

In VS Code, the tests of a project are in the Testing panel, and the "▶ Run test" links above each test start a run there. VS Code's own keys rerun and select runs from the keyboard (on macOS Cmd, elsewhere Ctrl; each is Cmd+; and then the letter):

| Keys | Does |
|---|---|
| Cmd+; L | run the last run again, from any file |
| Cmd+; E | run the failed tests again |
| Cmd+; A | run all tests, of every project open |
| Cmd+; F | run the tests of the current file |
| Cmd+; C | run the test the cursor is in |
| Cmd+; Cmd+X | cancel a run |
| Cmd+; P | run the tests of this file's project (Stitchwort) |
| Cmd+; W | turn run on save on or off (Stitchwort) |

With run on save on, each save of a `.sw` file runs the project's tests again. The test cache means only the tests whose code changed are computed, so the panel updates with what your edit touched. It is off until you turn it on, and applies to the whole window, or to one test, file or project through the eye beside it in the Testing panel. A file outside a project has no Testing panel entries: its run links report in a message instead.

## When a test fails

When a test's condition is a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=` or `=`), a failure shows its two sides. For two lists or two texts that differ, it also shows where they first differ:

<!-- snippet: failing/tests.sw -->
```stitchwort
-- Tests that fail on purpose, to show what `stitchwort test` says.
import Std (Fail, List, Nat, Text)

def parse (line: Text): List Nat := line.split ',' |> .filterMap Text.toNat

def parseStrictly (line: Text): {Fail} List Nat := line.split ',' |> .toList |> .map Text.toNatOrFail

def isSorted: List Nat → Bool
  | [a, b, ..rest] => a ≤ b ∧ isSorted [b, ..rest]
  | _ => True

test "parses the example" := parse "1,2,4" == [1, 2, 3]
test "both parts" := parse "7" == [7] ∧ List.length (parse "1,x") == 2
test "sorted" := isSorted (parse "3,1,2")
test "all small" := List.all (parse "1,2,3") (n => n < 3)
test "parses strictly" := parseStrictly "1,x" == [1]
```

<!-- output: test failing/tests.sw -->
```text
  ✗ parses the example  ran  (`==` is False)
      left:  [1, 2, 4]
      right: [1, 2, 3]
      first difference at [2]: 4 vs 3
  ✗ both parts          ran  (`==` is False)
      left:  1
      right: 2
      in: List.length (parse "1,x") == 2  (failing/tests.sw:13:41)
  ✗ sorted              ran  (`<=` is False)
      left:  3
      right: 1
      note: the part of it that is false is `a <= b`, in `isSorted`
  ✗ all small           ran  (`<` is False)
      left:  3
      right: 3
      in: n < 3  (failing/tests.sw:15:52)
      note: the first item it is false for is `3`, at [2]
  ✗ parses strictly     ran  (failed: expected a whole number, got 'x')
5 test(s): 0 passed, 5 failed (0 from the cache)
```

- **"parses the example"** shows both lists and the path to the first difference (`[2]`; for nested values something like `[0].tags[2]`, with the two parts found there, or the two constructors if they differ). Two long texts are shown around the place they part. A `Map` or `Set` is shown by its first eight entries; where two look alike that far, the line says what only one of them has (`only the left has 40, only the right has 50`), or which key has two values. `Bytes` that are the UTF-8 of a text, such as a response's body, are shown as the text, `"{\"pence\":320}".utf8`, and compared as texts; other bytes as their length and first bytes in hex, `<3 bytes: ff 00 0d>`. A value of a type with a `Show` instance you wrote is shown by it, so a `Show` that hides a secret hides it here too.
- **"both parts"** is an `&&` of comparisons: the failure names the first one that was false, with its text and position (`in:`).
- **"all small"** asks something of every item of a list: the failure names the first item it is false for, with its place in the list, and compares the two sides for that item. It does the same through a function of yours that calls `all`. For an `any` that finds nothing, or a false `x ∈ xs`, it shows the list.
- **"sorted"** calls a function of yours. The failure goes into it, through the `match`, `if` and `&&` that ran, to the comparison that was false.
- **"parses strictly"** calls code that may fail ([below](#testing-effectful-code)), and it did: the test fails with the message.

A test that is a `match` shows the comparison in the arm that ran, so `test "parses" := match parse text with | Ok tree => tree.dump == expected | Err _ => False` says what `tree.dump` was and what `expected` was, as `tree.dump == expected` would outside the `match`. If the arm that ran is `Err _ => False`, there is no comparison to show, and the failure says what the `match` was on: ``the `match` on `Err "gone"` takes an arm that is `False` ``. An `if` whose branch is `False` is told the same way. For `a || b` the failure shows both sides, since neither was true, and for `!a` it shows what was true.

All this holds for a test that calls code that may fail or is `Partial`, too. The explanation stops at code run under a handler for an ability it performs, such as a check made inside `State.run`: there, and in a function that is opaque, all the test can say is `evaluated to False`. Rewrite such a test as a comparison to see the values.

The sides are computed again only when a test fails, so passing tests don't pay for the explanation.

## Testing effectful code

A test may call code that fails (`Fail`) or gives up (`Abort`): if it does, the test fails and shows the message, as "parses strictly" did above. So a parser is tested by calling it, and a failure the test expects is compared as a value, with `Fail.toResult`:

<!-- snippet: testing.sw#fail -->
```stitchwort
def parsePair (line: Text): {Fail} (Nat, Nat) := match line.split ',' with
  | [a, b] => (a.toNatOrFail, b.toNatOrFail)
  | _ => Fail.fail "expected two numbers, got '${line}'"

test "a pair" := parsePair "3,4" == (3, 4)
test "not a pair" := Fail.toResult (() => parsePair "3") == Err "expected two numbers, got '3'"
```

A test that is `False` without failing shows its sides as any test does, each computed on its own: `solvePart1 (parse example) == 290521` shows what `solvePart1` gave. A side that fails on its own is shown as `failed: ` and its message.

No other ability can go unhandled in a test (`E-ABILITY`): `State` needs a starting state, `Each` a choice of which branches must hold, `IO` and `Files` aren't repeatable. A test runs them through a handler, which turns the computation into a value to compare. For `IO`, `IO.simulate` runs a computation against a list of input lines, and gives the lines it printed and its result:

<!-- snippet: testing.sw#io -->
```stitchwort
def greetAll(): {IO} () :=
  let names := IO.readAllLines()
  names.map (name => IO.print "Hello, ${name}!")
  IO.print "Greeted ${names.length}"

test "greets everyone" := (IO.simulate ["Ada", "Grace"] greetAll).fst == ["Hello, Ada!", "Hello, Grace!", "Greeted 2"]
```

For your own abilities, the handler you'd write anyway is usually the test's handler too, like `collectLog` in [chapter 8](08-abilities.md). This is one of the main reasons for abilities: the code under test is the real code, and what changes in a test is only what its operations mean.

## Organising tests

In a single file, tests sit beside the code. In a project, put them in a namespace of their own, as the shop project does (`Shop.Tests`) and as `aoc/` does (`Aoc.Year2025.Day01.Tests`). `stitchwort test Shop` runs the tests of `Shop`, every namespace under it, and every namespace those use; `stitchwort run` doesn't check them.

A test with a puzzle input can read the file at check time with `include "path"`, which is a `Text` literal with the file's contents. Editing the file reruns exactly the tests that include it:

<!-- snippet: ../../../aoc/src/Aoc/Year2025/Day01/Tests/Input.sw -->
```stitchwort
--| The real puzzle input (aoc/inputs/2025/day01.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2025.Day01.Tests
import Aoc.Year2025.Day01 (..)
import Std (Fail, List, Result, Text)

def inputTurns: Result (List Turn) Text :=
  Fail.toResult (() => parseTurns (include "../../../../../inputs/2025/day01.txt"))

test "real input, part 1" := solvePart1 inputTurns.orFail == 1076
test "real input, part 2" := solvePart2 inputTurns.orFail == 6379
```

A constant such as `inputTurns` is computed once and kept for every test, while `solvePart1 (parseTurns (include …)) == 1076` parses the input again in each test. So keep the parsed input as a constant, and in a test unwrap it with `.orFail`, which fails the test with the parse's message: `solvePart1 inputTurns.orFail == 1076`.

## Tests and proofs

A test is a runtime check of one case, like a unit test in other languages; a theorem ([chapter 10](10-proofs.md)) covers all of them, and the checker checks its proof. Keep tests of edge cases beside a theorem that covers them anyway: they document the cases and fail with a clearer message.

## Two runtimes

Tests run as native code, the same way `stitchwort run` runs a program: the tests are compiled together first, which pays off when they compute a lot (an AoC day's tests on its real input run three or four times faster) and costs a few tens of milliseconds when they don't. A test native code can't run goes to the machine, the bytecode runtime, so the results are the same either way, and so is the cache. `--verbose` says which tests ran natively. `stitchwort test --machine` runs them all on the machine, and `stitchwort test --reference` on the type checker's own evaluator, the reference that defines what programs mean; it's slower, and the repository's own tests check that they always agree. `--native` is the default made explicit; it needs a build with the `native` feature, which `task build` makes.

Plain `stitchwort run` already runs native code. `--native` doesn't make a run faster; it only changes what happens when native code refuses a program. Plain `run` falls back to the machine, with a warning. `--native` stops with an error.

A first run after an edit also re-checks the changed code, which takes seconds. To see why a run was slow, use `--verbose`: it prints how long compiling took, and what came from the native code cache. `/usr/bin/time -p`'s `user` figure is CPU time, which a loaded machine doesn't change.

## Property tests

There are no property tests yet. A theorem's statement is searched for counterexamples, small inputs first and then random ones, when its proof fails, and `stitchwort check --counterexamples` searches every theorem's ([syntax.md, Counterexamples to a theorem](../syntax.md#counterexamples-to-a-theorem)); property tests, `test` with parameters, are designed and come later ([counterexample-search.md](../proposals/counterexample-search.md)).

More: [syntax.md, Declarations](../syntax.md#declarations) (test failures), and [testing.md](../testing.md) (how the compiler itself is tested).
