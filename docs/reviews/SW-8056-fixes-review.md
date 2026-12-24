# SW-8056, the fixes: a second review

Reviewed: `lane/SW-8056-fixes` at c75b65317c, mainly 1491c29c73, by a reader who wrote none of it, 24 Dec 2026.
"Main" is batch 45's compiler and library; "first version" is the lane before the fixes (8d5e9b9999's compiler).
The first review is [SW-8056-computed-calls-review.md](SW-8056-computed-calls-review.md).

## Verdict: merge after fixes

Where the rule fires it is right: once, in order, and the same on all four runners. Two things to fix first, both small:

1. An `if` line whose computed call can't run has lost its warning, and one that was an error on main is accepted. Both do nothing, silently.
2. The fixes stopped running a call whose function a method returns (`table.getOr whisper "x"`), which the first version ran.

The programs below share these definitions, with `import Std (Fail, IO, Nat, Option, Text)`:

```
def shout (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}"
  1
def whisper (tag: Text): {IO} Nat :=
  IO.print "ran ${tag}, quietly"
  2
def bad (why: Text): {Fail} Nat := Fail.fail why
def good (why: Text): {Fail} Nat := 5
```

## Findings, by cost to a user

### 1. A branch whose call can't run: the warning is gone, and an error became silence

```
def oneArm (c: Nat): {IO} Nat :=
  if c == 0 then (if c == 0 then bad else good) "x" else 3
  0
def bothArms (c: Nat): {IO} Nat :=
  if c == 0 then (if c == 0 then bad else good) "x" else (if c == 0 then bad else good) "y"
  0
```

| | Main | Now |
|---|---|---|
| `oneArm` | W-NO-EFFECT, "a computation that is never run" | nothing |
| `oneArm` with `shout`/`whisper`, in a function without abilities | W-NO-EFFECT | nothing |
| `bothArms` | E-TYPE-MISMATCH | accepted, nothing |
| `let r := ` the value of `bothArms`, `r` unused | E-TYPE-MISMATCH | accepted, nothing |

Each then prints its 0 and runs neither call. The first version still warned on the first three. syntax.md says such a line warns.

Cause, by reading: `plainly_or_run_branches` calls `comp_infer`, whose last case wraps a call that can't run as a value (`done`). So the `if` as a
whole is "run" with a computation as its result type, the function returns `ran = true`, and the caller skips `check_value`.

Should: count it as run only if the result type isn't itself a computation (`!is_comp_type(ty)`); otherwise let `plainly`'s answer stand. By reading, that
brings back the warning and both errors. Not tried. Add `oneArm` to `line-makes-computation.sw` and `bothArms` to the reject examples.

### 2. A function that a method or a generic function returns: the call is dropped

```
def table: Option (Text → {IO} Nat) := Some shout
def go (c: Nat): {IO} Nat :=
  let code := table.getOr whisper "x"
  0
```

| | Main | First version | Now |
|---|---|---|---|
| `let code := table.getOr whisper "x"` | dropped, silent | runs | dropped, silent |
| the same as a line | dropped, warns | runs | dropped, warns |
| as a last line, or a `let` with a type | E-TYPE-MISMATCH | runs | E-TYPE-MISMATCH |
| a generic function, `pickOr table whisper "x"`, as an untyped `let` | dropped, silent | dropped, silent | dropped, silent |

Choosing a handler from a table is probably the commonest computed function in a service, so this is the ticket's bug in a likely place. It isn't
a regression against main. (`let handler := table.getOr whisper`, then `handler "x"`, runs on both.)

Cause: `computed_head` now treats any method `dot::target` finds as "judged by its name". But `getOr`'s own type ends in `a`, so its name says nothing about
what the extra argument does. The same is true of a plain name such as `pickOr`, which was never covered.

Should: a head is judged by its name only if the name's own type takes all the arguments the call gives; with more, it is computed. At the
least restore the method case, and put a table lookup in `computed-call-beside-named.sw`.

A rarer relative: `(if c == 0 then same else same) shout "x"`, with `same (x: a): a`, runs as a line but is E-TYPE-MISMATCH as a last line or a typed `let`,
because `computed_call_reaches` reads the function's type before the arguments settle `a`. An error, not silence.

### 3. More weight for D4214 (Matt's)

Calls that can't run are silent in more places than the untyped `let` the question describes:

- **A callback with an unknown result type.** `timed (() => (if c == 0 then bad else good) "x")` in an `{IO}` function runs nothing and says nothing; by name
  it is E-ABILITY. syntax.md says a last line "is an error": untrue here.
- **An edit elsewhere.** With `shout` changed to `{Partial, IO} Nat`, an `{IO}` caller's `let q := if c == 0 then (if c == 0 then shout else shout) "y" else 3` stops
  running it, without a word. By name the caller would no longer check.

### 4. Checking time still grows about ninefold for two more levels, when branches hold callbacks

`let r := if c == 0 then (if c == 0 then again else once) (() => let r := …; r) else 3`, nested; user CPU seconds of `check --no-cache`, where a small
program takes 2.4 to 2.8:

| Depth | Main | Now | Main, a type error inside | Now, a type error inside |
|---|---|---|---|---|
| 4 | | 2.75 | | 2.90 |
| 8 | 2.71 | 2.78 | 2.68 | 5.03 |
| 10 | | 3.14 | | 9.52, E-INSTANCE-BUDGET |
| 12 | 2.37 | 4.84 | 2.36 | 14.92, E-INSTANCE-BUDGET |

At depths 10 and 12 the error shown is the budget's, not the real one. Nobody writes this by hand at depth 8, so it needn't hold the merge; a ticket. Without
callbacks (a `let` in a branch, nested) and in the function position (lambdas nested in the `if` that picks the function), depth 12 costs nothing measurable.

### 5. The words

- syntax.md: "as an operand, a `match`'s scrutinee, or an argument whose parameter has a known type it is `E-TYPE-MISMATCH`". `… == 1` and `"${…}"` give
  E-INSTANCE-NONE ("no `DecEq` instance for `{IO} Nat`"). Say "an error".
- syntax.md: "a last line … is an error" and "a line … warns" are untrue as in findings 3 and 1.
- `computed-call-passed-unrun.sw` opens "passed on unrun, as a call by name is". Not for its own `inIO`: `let kept: Thunk := one 3` in an `{IO}` function is
  E-TYPE-MISMATCH by name. A result `{IO} Thunk` is the same: accepted computed, refused by name. Drop "as a call by name is", or narrow it.
- `crates/cli/tests/running/run.rs`: the new test was put between `the_prompt_appears_before_the_program_reads` and its doc comment, so that comment
  now opens the new test's.

The other sentences I tried hold: a line, a `let` with and without a type, a last line, a callback, branches of an `if` and a `match` inside a callback,
`Some`, a list and a tuple (dropped, silent), a known parameter and a record field (E-TYPE-MISMATCH), the scrutinee, and a kept `let` later run by `Fail.orElse`.

## The questions

1. **Calls passed unrun on purpose.** Still unrun: a function-typed parameter or field, a partly applied call (also in a list and as a callback's result), a
   call returning a `() → {IO} Nat`, and a `Thunk` as an argument, list item, typed `let` or result. `resume` picked by an `if` was a warning and
   an error on main; now it matches `resume` by name, resumed once and twice. Record fields holding functions behave as on main. Polymorphic
   callers (`{e} a`) work with pure and effectful callbacks. Changes from main without a word: those the first review lists, and finding 1.
2. **What the undone elaboration leaves.** Nothing seen. `Snapshot` covers unknowns, queued checks, goals, references and lint facts; recorded reads aren't
   undone, which can only make the cache check again. Holes in the function or a branch are reported once, as are W-NO-EFFECT, W-LAMBDA-SHADOW and
   L-SHADOW. Editing the called function's abilities between cached checks gave the right output each time. Cost: finding 4.
3. **Branches elaborated twice.** Warnings aren't doubled. In five programs with an error in a branch (wrong argument, missing ability, two result types, an error
   before the call, an unknown name) the code matched the named twin's, and so did the place, except for the missing ability, which is
   reported where `r` is used.
4. **Proofs.** `byComputing` proves the same facts about the computed and named versions: a `let`, a typed `let`, a last line, a callback, a branch,
   and two tests. Pure computed calls stay transparent (`r = (if c == 0 then f else g) n` by `byComputing`, in a `{Fail}` function too). I didn't compare hashes.
5. **Words:** finding 5.

## What I ran

The compiler is the author's: `target/release/stitchwort`, built 14:39:12, after the last source edit (`effects.rs`, 14:34:36), and byte for byte the
one in the author's scratch folder. About 100 small programs with it, some also on main's compiler and the first version's. On `--native`,
`--machine`, `--js` and `--reference`: `resume`, thunks and polymorphic callers, default arguments, the proofs file, and a program mixing nested
matches, `map` and callbacks; each printed the same on all four, and where there was a named twin, the same as it. Findings 1 (`oneArm`) and 2 (the `let`)
are the same on all four.

Not run: any Rust test, the hash snapshots, `aoc`, `games/rogue`, `tools/fmt`, `check --std`. The fixes suggested are from reading, not tried.

## The fixes (after merging batch 46)

Written by this review's author, so they too want another reader. Everything above describes c75b65317c.

- **1.** `plainly_or_run_branches` no longer counts a result that is still a computation as run, so `oneArm` warns again, in a function without abilities too.
  `bothArms` is not the error it was on main but a W-NO-EFFECT: checking the second branch against the first one's type, `{Fail} Nat`, now succeeds, since a
  computed call runs in the row `Fail`. The two branches do agree, and the line says that it does nothing. The `let` twin is accepted and keeps the
  computation, exactly as `let r := (if c == 0 then bad else good) "x"` does: D4214's question, for both.
- **2.** A name or a method counts as judged only if its own type takes all the arguments (`takes_all`). `table.getOr whisper "x"`, `pickOr table whisper "x"` and
  `(if c == 0 then same else same) shout "x"` now run in all seven positions tried, a callback and a branch included. For these the call is elaborated with its arguments to
  learn its type, then again if it turns out to be a plain value.
- **4.** Half fixed, by keeping the plain try's error instead of finding it again: with a type error inside, depths 8, 10 and 12 now take 2.85, 3.39 and 5.42 s
  and all show the real error. The doubling stays: without an error, 2.99 s at depth 8 and 5.17 s at depth 12.
- **5.** The words, and the doc comment in `run.rs`, are corrected.
