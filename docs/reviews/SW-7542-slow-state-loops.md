# Why a `State` loop costs 3,550 instructions a step (SW-7542)

23 Dec 2026, Opus, a diagnosis: no compiler built, no code changed. It
follows [lean-benchmarks.md](../proposals/lean-benchmarks.md) §3.1.
**[measured]** is instructions retired, native code with `--optimize`,
(201,000 steps − 1,000 steps) / 200,000, by
[SW-7542-probes/measure.sh](SW-7542-probes/measure.sh) with a compiler
from 09:34 the same day. **[read]** is from the code or its IR dump,
**[estimated]** is a guess with its reason.

## Summary

- **The cause for `State` alone is one missed pattern.** Handler removal
  runs for `build --native --optimize`, but it looks for one of the two
  forms a state handler is lowered to. A handler written for a closed row
  (`Parse.runFrom`) has the form it knows. One written for any row and used
  where nothing else is performed (`State.run`, `State.exec`,
  `Emit.fold`) has the other, and is never considered.
- **The same loop with the same handler, its type narrowed from
  `{State s | e}` to `{State Nat}`, costs 179 instructions a step instead
  of 3,534** (20 times less), as little as the plain loop's 183
  **[measured]**.
- **`Fail` beside it is a different cause.** With a second ability in the
  row the state handler is at an *open row*, which handler removal leaves
  out by design (handler-removal.md §3.1). The loop costs 20,594. Written
  with one ability that has all three operations, it costs 215
  **[measured]**.
- **There is no second fault in the 3,550.** It is what the effect runtime
  costs for one operation: 7 allocations and their frees, two closures, a
  bind and calls of unknown functions. The continuation is not copied.
- **Fixes.** (1) Accept the second form: a few lines in one function, for
  `State` alone. (2) Handlers whose clauses use a variable from outside,
  which `Emit.fold` needs: medium. (3) `State` with `Fail`: a design, and
  Matt's decision. A brief for (1) is in §5.

## 1. Which rule declines it

`apply` in `crates/rt/src/direct/handlers.rs` collects handle sites with
`site` (line 895). Its inner `fold` accepts only

```text
%EffectRunPure(%EffectFoldStateComp(ret, dispatch, c))   applied to the first state
```

What reaches it for `State.exec 0 (() => stateful 0 n)` is **[read, from
`STITCHWORT_DUMP_IR`]**

```text
apply %EffectFoldState(λ5, λ7 dispatch, Probe.stateful(0, v0))(0)
```

`fusion.rs` (`StateFusion::carrier`) makes both forms from the same kind
of handler. The carrier `Comp NoOp NoRes (S -> R)`, a handler with a closed
row, gives `FoldStateComp` under `runPure`. The carrier `CompIn Empty (S ->
R)`, the empty-row copy of a row-generic handler, gives `FoldState`, with
no `runPure` around it. `site` has no case for the second, so the list of
conventions is empty and `apply` returns before making anything. The later
test, `qualifies`, would pass: neither lambda captures anything and all
three clauses resume last **[read]**.

**The reports.** `STITCHWORT_DIRECT_RESIDUALS`, `_SIZES` and
`_HANDLERS=0` all work for `build` **[measured]**, though
`docs/testing.md` lists them for `run` only. But they report on handlers the
pass accepted. For a handler it declined they print nothing, so this case
looks the same as a program with no handlers.

**Variations** **[measured]**, instructions a step:

| Changed | Result |
|---|---:|
| The original, `State.exec` under `if … else if` in `main` | 3,550 (SW-7538) |
| `State.exec` directly in `main`, one mode | 3,529 |
| In a pure function, away from `IO` and `Fail` | 3,534 |
| Recursion on a list, not a `Nat` | 3,647 |
| A user's own row-generic handler, `{State s \| e}` | 3,529 |
| **The handler's type narrowed to `{State Nat}`** | **179** |
| The narrowed handler with `STITCHWORT_DIRECT_HANDLERS=0` | 3,522 |

So `main`'s row, the `if`, the recursion's shape and `modify` against
`get`/`put` don't matter; how the handler's row is written does.

## 2. What the instructions do

Allocations a step, from breakpoint counts at two sizes **[measured]**:

| Loop | Operations a step | Allocations | Closures | Binds | Instructions |
|---|---:|---:|---:|---:|---:|
| `modify` | 1 | 7 | 2 | 1 | 3,534 |
| `get`, `put` | 2 | 12 | 2 | 2 | 6,209 |
| `get`, `ensure`, `put`, with `Fail` | 2 | 35 | 7 | 5 | 20,594 |
| `modify`, handler removed | 0 | 0 | 0 | 0 | 179 |

Where the time goes, by innermost function. This is `sample` on a busy
machine, so shares of time, not instructions, from 608 and 1,456 samples;
the grouping by name is mine **[measured, rough]**:

| | `modify` | with `Fail` |
|---|---:|---:|
| Allocate and free (`mi_malloc`, `mi_free`, …) | 26% | 20% |
| Drop reference-counted values (`drop_glue`, `Fun::drop`, …) | 27% | 22% |
| The effect loop (`sw_eff_step`, `state_step`, `rt_loop`, …) | 22% | 19% |
| Call function values and build closures (`sw_apply_prepare`, `apply1`, `sw_closure`, …) | 17% | 25% |
| The program's and std's own code | 8% | 11% |

- **The continuation is captured, not copied.** Capturing keeps a pointer
  to the pending list, and a list used once is taken apart in place
  (`push_pending`, `state_step` in `effect.rs`) **[read]**. The cost is the
  same per step at every size **[measured, SW-7538]**.
- **Why `Fail` costs so much more.** `get`/`put` is already 6,209 against
  `modify`'s 3,534, so `Fail` adds a factor of 3.3, not 6. The check
  itself performs nothing when it passes. What changes is the state
  handler's route **[read]**:
  - `Std.State.run` runs as the generic function, with its row passed as a
    run-time value (`State.run(Ops, Total, …)`).
  - It is `FoldIn`, not the state loop, so each operation builds a closure
    holding the state and a lazy resumption, which an outer loop then
    takes apart.
  - `%EffectTranslate` nodes rename operations between the rows: one
    around the whole loop, one around each `Fail.ensure`.

## 3. Which shapes are fast

All **[measured]**; the last column is the same program with a handler
written for the closed row, which is what fix 1 should give.

| Shape | Removed? | Instructions a step | Closed-row handler |
|---|---|---:|---:|
| Plain loop, no abilities | – | 183 | |
| Counter: `State.modify` in a recursion | no: `FoldState` | 3,534 | 179 |
| `State.get` then `State.put` | no: `FoldState` | 6,209 | 179 |
| `State.update` | no: `FoldState` | 7,703 | 200 |
| Accumulator over a list, recursion (building the list is 286 of it) | no: `FoldState` | 3,647 | 423 |
| The same with `forEach` | no: `FoldState` | 3,954 | 422 |
| Numbering a list, not a tail call | no: `FoldState` | 9,405 | 786 |
| `Emit.fold` | no: `FoldState`, and a clause captures | 3,172 | needs fix 2 |
| A closed handler whose clause uses a parameter | no: captures | 3,613 | needs fix 2 |
| A handler without a state (`ask` gives a value) | no: not a state handler | 4,409 | |
| A recursion that can fail, `Fail.toResult` | not needed: a passing check performs nothing | 227 | |
| `Fail.ensure` in a `forEach` (list included) | no: not a state handler | 1,246 | |
| `State` and `Fail`, recursion | no: open row | 20,594 | |
| `State` outside, `Fail.toResult` inside | no | 15,643 | 15,616 |
| `State` and `Fail` in a `forEach` | no: open row | 11,834 | |
| Two states (`State` and a user's `Flag`) | no: open row | 20,180 | |
| `State` with `IO` in the row, printing nothing | no: open row | 10,645 | |
| `State` with `Partial` | no: another form, `foldD` | 16,437 | |
| One ability with `get`, `put` and `halt`, closed | **yes** | 215 | |

In short, of everyday code only parsers and handlers a user writes for one
closed row are fast. Every use of std's `State` is slow today. Fix 1 makes
the closed uses fast; anything beside `State` in the row stays slow.

**Who has this.** Outside std, two `.sw` files call `State.run`, `exec` or
`eval`: a test in AoC 2024 day 21 (closed row, so fix 1 applies) and the
roguelike's `withSeed` (row-generic, so not where it runs with other
abilities) **[read]**. The benefit is for users' programs and the Lean
comparison, not for the repo's.

## 4. The fixes

### Fix 1: `site` also accepts `FoldState` (small)

- **Where:** `site` in `crates/rt/src/direct/handlers.rs`. Accept
  `Prim(FoldState, [ret, dispatch, c])` without `RunPure`, in both the
  `let` and the applied form.
- **Why it is right.** The two forms differ only in what the fold and `k`
  return, `Done` of the state's function or the function itself
  (`effect.rs`, `EffectOp`). A convention never uses `k`: `classify`
  refuses a clause that mentions it. Applied to a state, both forms give
  the same `R`. So the existing residual fold (`RunPure` of
  `FoldStateComp` with the residual lambdas) stays right for the new form.
  The one use of `k` is the dispatch's last `R` arm, which no operation
  reaches at the empty row; make it unreachable in the residual dispatch,
  so it can't be run with the wrong kind of `k`.
- **What stays the same.** Results, the order of effects and which `?` is
  reached, by the pass's existing argument: it is the same translation for
  handlers with the same clauses. Terms, hashes and proofs aren't touched.
- **What changes.** A handled recursion that isn't a tail call gets the
  ordinary depth limit (16 million calls natively, 2 million on the
  machine) in place of the heap's. Parsers already have this (Q1 of
  handler-removal.md). It newly reaches `State` users, so name it in the
  log entry.
- **Gain:** `modify` 3,534 to about 180, `get`/`put` 6,209 to about 180,
  `State.update` 7,703 to about 200 **[estimated, from measuring the same
  programs with a closed handler]**. SW-7538's `State` row should go from
  41 times Lean to about 1.8, the plain loop's ratio **[estimated: equal
  instructions, cycles not measured]**. Its `State` and `Fail` row doesn't
  move.
- **Risk:** low. More handlers become conventions, so a program may gain
  twins that are partly residual, which was once a large loss (§2.6 there).
  The one such probe, `State` around `Fail.toResult`, was unchanged (15,616
  against 15,643) **[measured]**.

### Fix 2: clauses that capture (medium)

`site` and `qualifies` refuse a handler whose lambdas capture anything.
`Emit.fold` captures its step function, and a user's handler often uses a
parameter. The design has this already: a convention's *environment*,
passed to the twins beside the state (handler-removal.md §2.2). It isn't
built. It changes every twin's parameters, the direct entries and the
residual fold's closures, so it is a lane of its own after fix 1.
`Emit.fold` 3,172 to roughly 200 to 300 **[estimated, from
`State.update`'s 200 plus a call of the step function]**. Risk: medium;
one convention's twins would serve sites with different captures, so an
environment passed wrongly gives a wrong answer, not a slow one.

Handlers without a state (the reader, `Fail.toResult`) are a third form,
`Fold` or `FoldForwarding`. That is stage 4 of the design, "twin first",
and stays so.

### Fix 3: `State` with `Fail` (a design, Matt's decision)

The general open row was declined twice: handler-removal.md §3.1 and
effect-runtime-option-b.md (D3918: reopen when a real program spends a
fifth of its run there). Option B would gain at most about 31% by its own
bound, so it isn't the answer here.

A narrower case avoids the objection in §3.1, that an operation passing
outwards must save the pending calls. **`Fail.stop` answers `Empty`, so
nothing can ever resume it.** In a row whose other abilities all have only
such operations, passing one outwards is an early return, which twins
already have as `Raised`. It needs four parts:

1. Lowering records which abilities have only operations answering
   `Empty`; the IR doesn't know types.
2. The state handler is copied for its known row and becomes a state fold
   there; today both happen only at the empty row.
3. The translation reads through `%EffectTranslate`, renaming operations
   as it goes.
4. At the handle site, `Raised` of an outer operation performs it in the
   code around.

Ceiling: 20,594 to about 215 **[measured on one ability with all three
operations]**. It wouldn't help `IO`, `Partial` or two states. It is a
note in `docs/proposals/` first, with a review: the row condition in part
1 is what makes it sound.

### Fix 4: say when a handler is declined (small)

With `STITCHWORT_DIRECT_RESIDUALS` set, write a line for each state fold
left in place and the reason (open row, a capture, a clause that doesn't
resume last), and correct the `docs/testing.md` rows to `run`, `build`.
It would have answered this ticket in a minute, and can go in fix 1's lane.

## 5. Brief for a build lane: fix 1, with fix 4 (Opus)

> **Goal.** `State.run`, `exec` and `eval` at a row with nothing else in it
> compile to plain loops. `docs/reviews/SW-7542-probes/modify.sw` goes from
> 3,534 instructions a step to 200 or less, `get-put.sw` from 6,209 to 200
> or less, `update.sw` from 7,703 to 250 or less, `foreach.sw` from 3,954 to
> 450 or less. Stop and report if `modify.sw` is above 1,850.
>
> **Read.** This file, §1 and §4; the module comment of
> `crates/rt/src/direct/handlers.rs`; `FoldState` and `FoldStateComp` in
> `effect.rs` and `fusion.rs`.
>
> **Change.** `site` accepts `FoldState` applied to one state, as it accepts
> `RunPure(FoldStateComp)`. The residual fold stays `RunPure` of
> `FoldStateComp`. Make the closed row's last arm unreachable in the
> residual dispatch. Bring the module comment (the handle site's form) and
> handler-removal.md §2.2 up to date. With `STITCHWORT_DIRECT_RESIDUALS`
> set, name each state fold declined and why; correct the switches' rows in
> `docs/testing.md`.
>
> **Not in scope.** Captures, open rows, `Partial`, handlers without a state.
>
> **Tests**, in `crates/native/tests/it/handler_direct.rs`. New ones use
> `agrees` (the reference runner, then machine and native with the pass on
> and off) and assert that twins were made, which fails before the change:
> 1. `State.run` with `get`, `put`, `modify` and `update` in one loop,
>    printing the state and the result;
> 2. a row-generic handler with a clause that never resumes, taken and not
>    taken;
> 3. two `State.run`s of different state types in one body, and one inside
>    the other;
> 4. a computation kept as a function value and run under `State.run`,
>    which takes the residual fold;
> 5. a clause that resumes twice in a row-generic handler, which must make
>    no twins.
>
> Also run by name the existing ones a mistake would show in:
> `resuming_last_and_never_agree_with_the_pass_off`,
> `nested_handlers_and_stored_computations_agree`,
> `a_handler_for_two_abilities_with_an_abort_in_the_second_agrees`,
> `a_clause_that_resumes_twice_keeps_todays_path`,
> `a_deep_handled_recursion_fits_the_default_limits`,
> `two_handle_sites_in_sequence_agree`,
> `a_closure_whose_twin_is_not_wholly_direct_agrees`.
>
> **Measure** with `measure.sh` before and after, all probes: none may get
> more than 2% slower. The `*-closed` probes are the target for their
> partners. Baseline by `task build:base`. Performance-log entry, naming
> the depth limit's new reach. For the orchestrator's verifier or Overmind:
> expressions and scan (expected unchanged, since `Parse.runFrom` already
> has the known form) and the effect fuzzer.
>
> **Expected:** 30 min.

## 6. Not found out

- Cycles. No quiet window was booked; instructions answered the question.
- The instructions behind each of the runtime's functions: the profile is
  time samples. A runtime built with `call-counts` would give exact calls.
- Whether a large program still inlines `State.run` where it is used. If
  not, the site is inside `State.run`'s empty-row copy and the computation
  is an unknown function, reached by a direct entry: slower than the table,
  still far faster than today **[estimated]**.
- Fix 1 itself: nothing was built, so its gain rests on the closed-row
  handler standing in for it.
