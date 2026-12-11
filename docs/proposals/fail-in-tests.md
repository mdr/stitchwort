# Tests that may fail (SW-6583)

**Status:** proposal, 11 December 2026, waiting for Matt's decisions D4044
to D4047. Asked for by the AoC session. **[ran]** marks what was run with
`target/release/stitchwort` built from `main` at `07c5ec81b`, **[source]**
what was read in the code, **[grep]** counts over `aoc/`.

## The problem

Nearly every AoC parser and solver is `{Fail}`, and a test can't perform
`Fail` today, so tests wrap and compare `Result`s:

```
def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => Board.parse input |> solvePart1)
test "the first example takes 290521 microseconds" := trySolve1 example == Ok 290521
```

[grep] 108 such wrapper `def`s sit in `aoc/**/Tests/`, and 455 tests
compare `== Ok …` in the 231 files that use `Fail.toResult`. Calling the
`{Fail}` code directly is refused with a note that misleads in a test
[ran]: "add `Fail` to the function's type (`-> {Fail …} …`), or handle it".

## The change

A test body may perform `Fail`, with no new syntax, exactly as D1183 let it
run `Partial` code (`docs/proposals/partial-tests.md`):

```
test "the first example takes 290521 microseconds" := solvePart1 (Board.parse example) == 290521
```

If the body fails, the test fails and shows the message; otherwise its
`Bool`, or decided proposition, is the result as now.

### Settled points, each with a recommendation

1. **Reporting.** A failure is a failed test (✗, counted in "failed"), but
   its reason line says it failed rather than came out false, with the
   message, under the test's name and location as now:
   `✗ the first example …  ran  (failed: line 3, column 1: expected a turn
   like L68, got 'X')`. One outcome, two reasons, as pytest does: an
   exception in a test body is FAILED, like a false `assert`; ERROR is kept
   for fixtures and setup ([pytest fixtures][pyfix], [Stack Overflow][so]).
   Rust's `#[test] fn … -> Result<(), E>` likewise fails on `Err` and prints
   it, and `?` works in the body ([Rust book §11.1][rust]). A false result
   keeps today's probe (left/right sides) where the sides can be computed
   apart from the run; a side that performs `Fail` is computed under
   `Fail.toResult` and shown by its `Ok` value (it didn't fail, or the test
   would have).
2. **Tests that expect a failure** keep `Fail.toResult (…) == Err "…"` (113
   AoC tests [grep]); no matcher. It already checks the exact message and
   prints both sides when it differs [ran]. Rust also keeps "expect an
   error" as an ordinary comparison (`assert!(value.is_err())`, and
   `#[should_panic]` can't be used on `Result` tests [rust]); pytest's
   `pytest.raises(match=…)` [pyraise] exists because exceptions aren't
   values there, and in Stitchwort they are.
3. **Cache.** `Fail` is pure: a test's outcome depends only on its term,
   whose content hash is the cache key (`Cache::key`: compiler, evaluator
   fingerprint, modes, hash) [source]. So both outcomes are cached as now.
   The message is kept too, as a second line of the result file after
   `failed`, so a cached failure still shows it without rerunning (a parse
   of a real input can take seconds). A total test's term and hash are
   unchanged (below), so existing results stay valid; the evaluator
   fingerprint changes with `test_run.rs`, so the cache is rebuilt once.
4. **Decided propositions.** Unchanged rules: `a = b` needs values, so with
   a `{Fail}` side it gives today's E-INSTANCE-NONE with its good note
   ("Bind it first, `let m := …`, then compare `m = 42`") [ran]; `==` takes
   computations directly. A test is checked as the body of
   `def t(): {Fail} Bool` is, so it behaves the same.
5. **Fail and Partial together.** Allowed: `{Fail, Partial} Bool`, stepped
   as a partial `main` with `Fail` is, which the runners already do
   (`MainRow`, `RunError::Failed`) [source].
6. **Other abilities.** std's abilities [source]: `Fail`, `Abort`, `State`,
   `Emit`, `Each`, `Parse`, `IO`, `Terminal`, `Files`. Recommend `Fail` and
   `Abort` (giving up without a message: "failed: gave up (`Abort`)").
   The others need a choice only a handler can make (`State`'s starting
   state, which of `Each`'s branches must hold, what `Emit`ted values mean,
   `Parse`'s input), and `IO`, `Terminal` and `Files` aren't deterministic,
   so tests keep using `IO.simulate` and the like.
7. **Checker, editor, playground.** They never run tests (D1183), so the
   only change they see is that such a test now checks instead of
   reporting E-ABILITY. The playground's Tests tab shows the message
   through the same driver code (`crates/web` `test` reads `Outcome`).
8. **What the AoC code gains.** Up to 455 `== Ok` comparisons lose their
   `Ok`, and most of the 108 wrappers can go. One care point: a shared
   constant such as `def input: Result Board Text := Fail.toResult (…)` is
   computed once and kept for every test on the machine and native code
   [source: `NativeTestRun`], while `Board.parse (include …)` written in each
   test parses again per test. Keep the constant and write
   `solvePart1 input.orFail == 290521` (`Result.orFail` is std's). The
   guide should say so, and the sweep should follow it.

Lean's `#guard` takes a `Bool` or a decidable proposition, as a Stitchwort
test does today ([Init.Guard][lean]); it has no effect story to compare.

## Implementation outline

- **Elaborator** (`Elaborator::test`). Check as `Bool` first, so a total
  test's term and hash are unchanged. Generalise D1183's retry: on
  E-ABILITY for `Fail` or `Abort` add that ability to the row; on E-PARTIAL
  add `Partial`; retry against `comp_type` of the row (at most three
  tries). The E-ABILITY diagnostic needs to say which ability, as a field
  rather than parsed text. A non-partial `{Fail} Bool` is a plain `Comp`
  value (`Done b` or `Call (stop msg) k`), so the kernel side is unchanged.
- **Runner** (`test_run.rs`, `run_selected`, the three runners). Read the
  value: `Done True` passes, `Done False` fails, `Call stop msg` fails with
  `msg`; a partial row steps as now and maps `RunError::Failed`. `Outcome`
  gains the message (a `Failed { message }` reason, or `TestResult.detail`),
  stored in the cache file.
- **Report** (`crates/cli` test output, `crates/web`), the probe for
  `{Fail}` sides, the E-ABILITY note in a test ("or handle it" stays, the
  type advice goes).
- **Docs and tests.** Guide chapter 9's "tests can't perform abilities"
  and its `Fail.toResult` example; `docs/syntax.md`; an accept example
  with passing, false and failing tests (machine, native and reference
  agreeing); a cache test that a cached failure keeps its message.
- **Then, separately:** a DeepSeek sweep of `aoc/` tests (D4047).

**Size.** D1183's build (elaborator retry, reference and machine runners,
web, guide, example) took about 20 minutes of agent time (board "in
progress" 07:17, commit 07:34 on 25 Oct), with native support later
(SW-2543). This adds the message through `Outcome` and the cache, three
runners at once and the probe: estimate 45 minutes for one Opus lane
(elaborator and runners are core), plus about 30 for the AoC sweep.

## Decisions for Matt

- **D4044: let a test call code that can fail (`Fail`), failing with the
  message if it does?** The problem: AoC tests wrap every parser and solver
  in `Fail.toResult` and compare `== Ok …` (455 tests, 108 wrapper
  functions). The change: `test "…" := solvePart1 (parse example) ==
  290521` just works; if parsing fails, the test fails and shows why. No new
  syntax, like partial tests (D1183). [rec: yes]
- **D4045: also allow `Abort` (giving up without a message), and no other
  ability?** `Abort` is `Fail` without the message, so it fits the same
  way; `State`, `Each`, `Emit` and `Parse` need a handler's choices, and
  `IO`/`Files` aren't repeatable. [rec: yes, `Fail` and `Abort` only]
- **D4046: tests that expect a failure keep `Fail.toResult (…) == Err
  "…"`, with no new matcher?** It already checks the exact message and
  shows both sides when they differ (113 AoC tests use it). [rec: yes]
- **D4047: after the feature, sweep `aoc/` tests to drop the wrappers and
  `Ok`s, keeping shared parsed inputs as constants used with `.orFail`?**
  Estimated 30 minutes on DeepSeek; test results and speed unchanged.
  [rec: yes]

[rust]: https://doc.rust-lang.org/book/ch11-01-writing-tests.html
[pyfix]: https://docs.pytest.org/fixture.html
[so]: https://stackoverflow.com/questions/21513718/pytest-error-vs-fail
[pyraise]: https://docs.pytest.org/en/stable/how-to/assert.html
[lean]: https://lean-lang.org/doc/api/Init/Guard.html
