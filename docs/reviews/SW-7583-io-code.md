# Why code with `IO` in its row costs more a step (SW-7583)

23 Dec 2026, Opus, a diagnosis: no compiler built, no code changed. It
follows finding 1 of [open-row-handlers.md](../proposals/open-row-handlers.md)
§10. **[measured]** is instructions retired, native code with `--optimize`,
(201,000 steps − 1,000 steps) / 200,000, one run each, by
[SW-7583-probes/measure.sh](SW-7583-probes/measure.sh). **[hand]** is
measured on a stand-in I wrote. **[read]** is from the code or its IR.
**[estimated]** is a guess with its reason.

## Summary

- **The loop in the finding is one missed pattern, and it isn't about
  `IO`.** The step builds a closure, "what to do after the print", before it
  tests whether to print, and throws it away when it doesn't. It does not
  build a `bind`, as the finding said: that is only on the branch that
  prints. Building the closure in the branch that uses it gives 185 instead
  of 747 **[hand]**. Pure code pays the same way for any value that only
  one branch reads.
- **Other shapes have other causes**, four in all (the table). The dearest
  is `{IO, Partial}`: 3,441 a step without performing anything, because
  one other ability in the row turns off the plain recursion that
  `{Partial}` code gets.
- **`IO` at the root can be direct, and cheaply enough to be its own small
  project.** The run already knows when nothing stands between an operation
  and the host, so the choice between a direct copy and today's code can be
  made at run time, with no whole-program analysis (§3).
- **It hardly matters for the programs we have.** None of `bench/compare`,
  `aoc/` or `games/rogue` has a hot loop in `IO`-row code. The roguelike
  spends an estimated 3 to 6% there, about 4 M instructions a key in all;
  the others I looked at, under 0.1%.
- **Recommendation:** do fix 1, because it is small and helps pure code.
  Leave the rest until a program needs it; fix 3 is the one to take first.

| Shape | Now | Without the ability | Cause | Fix, and what it gives |
|---|---:|---:|---|---|
| Tail loop, `IO` in the row, no operation in it | 181 | 181 | none | |
| Tail loop, a print that never happens (`{IO}`, `{IO, Fail}`, a `Fail.fail`, a helper that prints, a user's ability) | 744 to 748 | 181 | A: closure built too early | 1: 185 **[hand]** |
| The same with two such prints | 1,306 | not written | A, twice | 1: about 190 **[estimated]** |
| Prints every thousandth step | 818 | 181 | A | 1: 260 **[hand]** |
| Prints every step | 7,583 (4,250 if `main`'s row is the loop's) | | B: an operation is a trip to the runner | 4: 300 to 600 **[estimated]** |
| Not a tail call, no operation | 1,023 | 539 | C: a `bind` a level | 4: 539 **[twin]** |
| Not a tail call, a print that never happens | 1,434 | 539 | A and C | 1: 1,037 **[hand]**; 4: about 540 |
| `foldLeft`, step in `{IO}`, no operation | 1,450 | 441 | C and D: the row is tested at run time | 2 |
| `foldLeft`, a print that never happens | 1,859 | 441 | A, C, D | 1: 1,471; 1 and 2: 561 **[hand]** |
| `forEach`, a print that never happens | 1,365 | not written | A, C, D | 1 and 2 |
| `map`, a print that never happens | 3,589 | 681 | A, C, D | 1 and 2; not tried by hand |
| `foldLeft`, `forEach`, printing every step | 9,027, 6,518 | | B, D | 4 |
| `{IO, Partial}`, no operation | 3,441 | 181 (`{Partial}`) | E: the partial pass declines the row | 3: 181 **[twin]** |
| `{IO, Partial}`, a print that never happens, every thousandth | 6,072, 6,150 | 181 | E | 3: 185 (estimated), 256 **[hand]** |
| `{IO, Partial}`, printing every step | 10,546 | | B, E | 3: 300 to 600 **[estimated]** |
| `{IO, Partial}`, not a tail call | 6,926 | 606 | E | 3: 606 **[twin]** |

Every "now" figure is measured. **[twin]** is the measured figure of the
same loop without `IO`.

## 1. The causes

**A. A closure built before the test.** `STITCHWORT_DUMP_IR=loop` on
`tail-never`, shortened **[read]**:

```text
let v5 = λ7[i, next, rest](_) => loop(i + 1, next, rest)
if i == 5000000 then %EffectBind(Call(print "half", done-k), v5)
else loop(i + 1, next, rest)
```

`Simp::bind` in `crates/rt/src/opt.rs` pushes a `bind` into the branches of
`if … then print else ()`. It names the continuation first (`let f = k`) so
as not to copy it. In the `else` branch the first monad law then applies it
away, and nothing moves the `let` into the one branch that still reads it:
`let_with` drops a `let` with no reader, but never narrows one. The profile
agrees: beside the loop itself it is all `mi_malloc`, `mi_free`,
`sw_closure` and drops **[measured, `sample`]**. Each print in a step adds
one closure, 562 instructions.

The same in pure code **[measured]**: a three-element list only a
never-taken branch reads costs 422 a step against 181 (`pure-pair`), and an
unused arithmetic result 671 (`pure-eager`). A record built early around an
array (`pure-record`) is freed at the head of the branch that doesn't read
it, so the array is still changed in place: 268 a step.
`Store.step` in `aoc/src/Aoc/Common/Solver.sw` builds a record early in the
same way (`let same := { … }` before a branch), but by the time of the
branch it is an argument of a helper function, so fix 1 wouldn't reach it
**[read, from its IR]**.

**B. An operation is a trip to the runner.** `run.rs` takes a computation
apart, looks for a handler among its frames, performs the operation and
calls native code again with the reply. In the profile of `tail-every`
nearly everything is `sw_eff_step`, `Runner::stepping`, drops and
allocation; writing the text is too small to see. When the caller's row is
larger (`main` at `{IO, Fail}` calling a loop at `{IO}`), the operation also
crosses a `translate`, which costs 3,333 more **[measured: 7,583 against
4,250]**.

**C. A pending call is a `bind`.** `total rest` followed by an addition is
`%EffectBind(total(rest), λ…)`: a node and a closure a level.

**D. Std's folds test the row at every element.** The program's copy of
`foldLeft` has the step built in, but still takes `Ops` and `Total` as
arguments and matches on both each time, although every caller passes the
same constants. `Simp::shape` counts a constructor with no fields as
nothing to copy for **[read]**. So the element's result, a `Done`, never
meets its `bind`.

**E. `{IO, Partial}` is declined by its type.** The pass in `direct.rs`
takes a definition only if `erasure.rs`'s `pure_partial` holds: its
operations are the group's own recursion requests over `NoOp`. With `IO`
beneath them it isn't a candidate, even when the body performs nothing,
and every recursive call goes back to being a request routed by the runner.

## 2. Does it matter?

What was looked at, not a sweep:

| Program | Instructions | Code at an `IO` row |
|---|---:|---|
| `bench/compare/deriv 10` | 75.9 G | a loop of 10 prints **[read]** |
| `bench/compare/k-nucleotide 100000` | 4.5 G | 25 lines printed |
| AoC 2020 day 15, 2021 day 15, 2024 day 7, 2025 day 1 | 4.8 G, 5.0 G, 107 M, 177 M | 2 lines printed each |
| `games/rogue`, piped keys | 4.1 M a key | about 24 lines a frame |

At 10,000 an operation, the first two rows come to under 0.01% and the AoC
days to about 0.03% at most **[estimated from the counts]**. A search of
the sources finds, outside `main` and tests, three functions with `IO` in
their row in `bench/compare` and four in `aoc/`; only `deriv`'s `nest` is a
loop, and I found no `forEach` or `foldLeft` that performs in the first
dozen lines of any `main` in `aoc/` **[read, by `grep`]**.

In the roguelike 3.4% of samples are in the runtime's effect functions
**[measured, rough: it leaves out their share of allocation]**; 24 lines at
9,000 would be 5% **[estimated]**. That code is under `Terminal.toIO` and a
`State` handler, so fix 4 alone wouldn't reach it. At 4 M
instructions a key takes a millisecond or so **[estimated]**, so nobody
would notice.

So the gain is for programs not written yet: a filter that reads and prints
every line, a simulation that logs now and then, a `{IO, Partial}` main
loop. At 10,546 instructions a step, a million steps is roughly 10 G.

## 3. Can `IO` at the root be direct?

Yes, and it needs neither a root convention over the whole program nor code
that is known to be called only from the root. `{Partial}` code sets the
pattern: `%tick()` is an operation native code performs in place, with an
error that stops the run. `%perform(op)` would be the same for `IO`,
`Files` and `Fail`.

**Choosing at run time.** Keep today's code for every definition, and add a
direct copy beside it where the whole definition translates. The entry
carries both. Whoever runs it decides: the runner enters the direct copy if
no handler frame (`Frame::Handle`) is pending; a fold, a captured
resumption or a handler takes today's code. The runner has this information
already, in `marks`. For `{IO, Partial}` the entry is where SW-7245 already
puts its own (`bindD(now r, G.body[run])`). For total `{IO}` code it needs a
new kind of node, which every place that takes a computation apart must
know; that is why it is a separate, larger fix.

| What must hold | How |
|---|---|
| Order of effects | `%perform` is a `let`'s value or in tail position, never an argument, and no later pass may drop or move it: `%tick`'s rule, checked by `Program::validate`. |
| `IO.simulate`, a user's handler of `IO` | A handler is a fold or a `Handle` frame, so today's code runs. |
| A handler that resumes twice above it | The same: the direct copy is never entered under a handler, so there is nothing to resume. |
| A handler inside the direct code | Such a definition doesn't translate at first and stays as it is. |
| Errors, exit status | `%perform` leaves the `RunError` (a failed write, bad input, `Fail.stop`'s message) in the run and stops native code as a refused tick does; the runner returns it. `ExitStatus` is `main`'s result: unchanged. |
| Step limit | An operation starts a new stretch, as `perform_and_go_on` does. |
| Depth limit | A recursion that isn't a tail call holds real frames: the ordinary limit and its note, as for `{Partial}` (D4112). |
| The playground's live runs | They wait for input by returning from the runner with nothing on the stack. A read performed in place can't, so a run that can pause keeps today's code. |
| JavaScript | Doesn't run this pass. |

So §4 of open-row-handlers.md is right that a whole-program root convention
is a different project; this is a smaller one that gets most of it. It
doesn't replace that note's stage 4, which is for code under a handler.

## 4. The fixes, by gain for effort

Agent time, all **[estimated]**.

1. **Build a value in the branch that reads it** (cause A). 30 to 45 min.
   747 to 185 for the commonest shape, for every ability, and for pure
   code. Low risk if kept to closures, partial applications and
   constructors.
2. **Copy a fold for its row** (cause D). About an hour. Treat a row
   constant passed on unchanged as a known argument in `specialise`. With 1
   and the step inlined, 1,859 to 561 **[hand]**. Risk: more copies, so
   code size and compile time; pure callers already use a separate copy.
3. **Direct `{IO, Partial}`** (cause E, and B inside it). 2 to 3 hours: the
   candidate test, `%perform` on both runtimes, the choice at the entry.
   3,441 to 181, and 10,546 to an estimated 300 to 600. The upper bound
   for a printed line is better known: building a number's text and writing
   it once at the end costs 1,085 a line where printing it costs 6,735
   **[measured]**.
4. **Direct total `{IO}`** (causes B and C). 2 to 3 hours after 3, for the
   new node. 1,023 to 539; 7,583 to an estimated 300 to 600.

The 300 to 600 is 181 for the loop plus a helper call, one or two
allocations and a buffered write; nobody has built it. Sketches in this
area have overpredicted, so 3 should stop if printing every step stays above
2,000.

**Not proposed:** moving any computation, not just an allocation, into the
branch that reads it (`pure-eager`). It can keep an array alive past a
change to it, which turns an in-place update into a copy. It needs its own
look.

## 5. Tests

- **Fix 1:** IR unit tests in `opt.rs`: read in one arm, in two of three, in
  all (unchanged), in a nested branch, read by the test itself (unchanged),
  read inside a lambda (never moved into the lambda's body). An allocation
  count for `tail-never`.
- **Fix 2:** the IR of a fold at `{IO}` has no match on the row; the number
  of copies for a program with folds at two rows.
- **Fixes 3 and 4:** the same program printed, simulated with `IO.simulate`,
  and run under a handler of `IO` that resumes twice, compared with the
  reference runner; a print before and after a `Fail`; a print in a
  recursion that isn't a tail call; output closed early; a runaway loop at
  the tick limit; `live_run.rs` unchanged; `tick_counts.rs` unchanged.

## 6. Brief for fix 1 (Opus or Sonnet, expected 40 min)

**Goal.** A `let` whose value is only an allocation, and which some but not
all branches of the code after it read, is built in the branches that read
it. `tail-never` goes from 747 to 190 or less, `pure-pair` from 422 to 190
or less.

**Where.** `crates/rt/src/opt.rs`. Either in `let_with`, beside the case
that drops an unread `let`, or as a walk of its own at the end of
`optimize`, over globals and lambda bodies. Prefer the walk: inside
`let_with` the `let` also tells the simplifier what the variable is
(`learn`), and later rules look for it there. Decide too whether
`optimize_twins` needs it, by measuring one `State` loop.

**The rule.** `let x = v; body`, with `v` a `Closure`, `PartialApp` or
`Ctor` whose parts are variables or constants. Go down `body` through
`let`s whose values don't read `x`, to an `If`, `Match` or `NumSwitch`
whose scrutinee doesn't read `x`. If at least one arm doesn't read `x`, drop
the outer `let` and put a copy at the head of each arm that does; then
repeat inside that arm. Otherwise leave it. Never move into a lambda.

**Why it is safe.** The value has no effect and isn't computed twice on any
path. What it captures was already held from the outer `let` on, so no array
is shared for longer than now, and in the other arms it is freed sooner.

**Check.** The unit tests of §5; the probes; one array program for copies
(`W-ARRAY-COPY` and the profile's "array copies"); `trmc` and `reuse` by
their own named tests, since both look at constructors bound by a `let`.
Step and allocation snapshots may fall; none may rise. Kernel terms, hashes
and results don't change.

**Limits.** Stop and report if a result, a message or an array-copy count
changes, or if `tail-never` stays above 300.

## 7. Not settled

- Cycles, compile time and executable size: nothing was built.
- What `%perform` costs, and so the figures for printing every step.
- Fix 1's effect on real pure programs: I found none that it is known to
  speed up.
- `forEach` and `map` after fixes 1 and 2 weren't written by hand.
- Reading (`IO.readLine` in a loop) wasn't measured; by the code it takes
  the same route as a print.
- The run-time choice at the entry was read from `run.rs`, not tried.
