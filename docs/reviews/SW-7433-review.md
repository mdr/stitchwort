# Review of SW-7433: closed data in bodies shared as constants

Branch `lane/SW-7433`, commits 73a0578cbc (the pass) and 3d07c0ebba (perf
log, step pin). Reviewer: Opus, 22 Dec 2026, paper lane. Precedent:
`docs/reviews/SW-7421-review.md`, Q2.

**Verdict: merge.** No correctness problem found. One behaviour change
outside D3447's letter (a constant's first use takes one more frame, so a
program at the exact frame limit can now run out), the same as every
constant since SW-7399; it is recorded below for the orchestrator, with a
recommendation to accept it.

## The change

`opt::share_closed_data` runs in `lower_roots` after `direct::apply` and
before pruning, `sums`, TRMC, `dead_params`, `reuse` and `slots`. In every
function body and every lambda with an `origin`, a constructor with fields
whose fields are literals, globals, constructors of these, or locals bound
by a `let` to a global becomes a `Global` of a constant. Constants are
keyed by the value's `Debug` form; an existing constant whose body is such
a value is reused. Not lifted: `Erased` fields, `DoneK`, closures, partial
applications, anything else (`_ => None` in `data`); the entry and
constants' bodies are not walked.

## Q1: can a shared value be mutated, compared by identity, or freed?

No. Every in-place path checks the count at run time, and a constant's
cache always holds one reference.

- **The cache holds a reference, on both runners.** Machine:
  `Instr::Global` clones `st.globals[g]` (`machine.rs`, the `Instr::Global`
  arm), and the value is stored there on `Ret::Const`. Native:
  `n1.rs` `global()` takes `clone_from` on a hit (count + 1); on the first
  use it computes the value, calls `sw_global_set`, which stores a
  `clone()` in `run.globals`, and hands the original to the register, so
  the count is 2. `sw_global` and `function_value` (`native_abi.rs`) also
  clone. `NativeRun::global` (for `test --native`) stores a clone.
- **Every in-place write is guarded by uniqueness.** Machine: `CtorReuse`
  and `DropReuse` test `unique(&cell.0)` (strong 1, weak 0) before
  `Rc::get_mut(..).expect("unique")`; `Unpack` uses `Rc::get_mut` and
  falls back to cloning fields. `value.rs`'s takes all go through
  `Rc::get_mut`. Native: the inline `unique` test (strong == 1, `n1.rs`)
  guards `Unpack`'s and `CtorReuse`'s unique paths and arrays; the
  `native_abi.rs` helpers (1877, 1919, 1975) are the same guarded forms.
  The reuse pass's soundness argument (`reuse.rs`, point 3) already relies
  on the run-time check, not on a static "fresh" fact, so a constant where
  a constructor was costs at most a missed reuse.
- **TRMC runs after, and never sees a lifted constructor as a cell.** TRMC
  turns `Ctor(.., recursive call)` into a cell with a hole; a lifted
  constructor has no call in it, so it is never a cell. A constant can be
  the *value* written into a hole: probe `alias.sw`'s `build` returns
  `[(7, On), (8, Off)]` in its base case, and the lane's IR has
  `Nil => %HoleFill(v1, v2, Probe.build.%36)`, the constant stored as a
  field; the constant itself is not written. (It reuses SW-7421's folded
  `%36` through the existing-constant key, which also shows that path
  working.) No hole operation exists before this pass: of the passes,
  only `trmc` makes them (`reuse` and `borrow` only read them), and
  `direct`, which runs before, never mentions them.
- **Records updated by reuse.** Probe: `start` returns the constant
  `%mk(True, 0)` (`Probe.start.%47`); `bumpAll` updates it five times with
  `{ t | total = .. }`; a later `start 2` still gives `total = 0` on both
  runners, main and lane.
- **Arrays.** As in SW-7421: `%ArrayFromList` is a `Prim`, so no array is
  ever a lifted value. Probe: `[10, 20, 30].toArray.set k 99` in a loop;
  the list became `Probe.arrLoop.%51`, every turn's `set` is visible only
  in its own turn; same output everywhere.
- **Text, big numbers.** `Lit` values were already constants of the pool
  (`Instr::Const` clones `image.pool[k]`), so a text or big number in a
  lifted constructor is shared exactly as before. Text's only identity use
  is `Rc::ptr_eq` as an equality shortcut (`text.rs:488`), which is a fast
  path to the same answer.
- **Identity.** No other `ptr_eq` or address comparison of runtime values
  in `crates/rt/src` or `crates/native/src`.
- **Freed.** A constant is freed only when the run's globals are dropped.
  Sizes are bounded by the source: a lifted value is written out in the
  code (or is an existing constant, capped by SW-7421's `FOLD_SIZE`).
- **Effect requests.** `L(%print("nobody"))`, `L(%stop(UnitValue))`,
  `Done(None)` and the like are now constants; `Call(.., done-k)` is still
  built (`DoneK` is not data). A request is only matched and wrapped by the
  effect runtime, and any reuse of its cell is behind the same uniqueness
  checks. Probe `fail.sw` (prints a constant `"nobody"` request in a loop,
  then `Fail.fail` with a constant message): identical output and exit 1,
  main and lane, native and machine.

"A constant always holds it, so it's never unique" holds on both runners.

## Q2: can two values with the same `Debug` form differ?

No.

- `Expr::Ctor(t, c, fields)` prints the type id and constructor index, so
  constructors of different types (or the same name in two types) differ.
- `Lit::Float` is stored by its canonical bits (`ir.rs`: "A `Float`, by
  its canonical bits") and `Debug` prints the `u64`, so `0.0` and `-0.0`
  differ and every NaN is the one canonical NaN. Probe `flt.sw`: `Some 0.0`
  is lifted, `Some (-0.0)` stays (`%FloatNeg` is a `Prim`), and `1.0 / x`
  gives `infinity`, `-infinity`, `infinity` everywhere.
- `Lit::Text` and `Lit::Chars` are different variants, so `"ab"` as text
  and as a character list don't share.
- `Expr::Global(g)` prints the id, and after substitution a `let`-bound
  local prints as its global, so equal keys mean equal values.
- `Erased` can't appear: `data` rejects it.

## Q3: effects and laziness

Unchanged results, messages and exit codes; one extra step and frame per
constant on its first use.

- A lifted value's fields can only reference globals. `Expr::Global` of a
  function or a native of arity 0 is a function value or `Erased`,
  computed without running anything. Of a constant, it runs that
  constant's body, which is pure: an effectful constant's value is a
  suspended computation (`L(..)`, `Done(..)`), performed only where the
  program binds it, and those sites are untouched.
- **When.** Before, `Some(G)` ran `G` (if not yet cached) where the
  constructor stood. Now the new constant `C = Some(G)` is first used at
  that same place and runs `G` inside `C`'s frame. Same point in the
  program, same order relative to every effect. If `G` stops the run, `C`
  is left uncached exactly as `G` is, so a retry behaves the same.
- **Let-bound globals.** `let v = G; .. Ctor(v)` becomes `Ctor(G)` inside a
  constant; the `let` is kept (the passes after `direct` keep every `let`),
  so `G` still runs at the `let` first.
- **Open goals.** An open goal standing for data is a constant whose body
  is `Unreachable`; the run reports the global it stopped in, which is the
  goal's own (`unreachable_at`), not the new constant's. Probe `goal.sw`
  (`Some ?` in a loop): byte-identical output on main and lane, both
  runners. (The hole lowers to an application of `loop.?1`, so it isn't
  lifted anyway.)
- **Cycles.** New constants are made only from function and lambda bodies,
  and reference only globals that existed before, or earlier new ones, so
  no new constant can depend on itself.

## Q4: why scan gains 18%

General to `Std.Parse` programs, not to the benchmark. The lane's IR dump
of `Aoc.Year2024.Day03` (`STITCHWORT_DUMP_IR='*'`, real input, answers
174960292 / 56275602 as on main) has 40 constants, against 10 on main.
Those on scan's hot path, tried at every position of the input, are all
in std's parser, not in the day:

- `Std.Parse.text`'s failure notes: `L(%note(Literal("mul(")))`,
  `L(%note(Literal(")")))`, `Literal("mul(")`, `Literal(")")`;
- `between`'s and `oneOfFrom`'s literal requests:
  `L(%literal(%mk(chars"mul(", Std.Text.sameChar)))`, and the same for
  `")"` and `"do()"`;
- `pick`'s `Literals(["do()", "don't()"])`, `Some(("do()", Do))`, the
  choices record and `Done(None)` and `L(%stop(UnitValue))` on each miss.

Each was a small tree of fresh cells (a request around a record around a
character list header), allocated, held in the parse state and freed per
try; it is now a count increment and decrement. scan's input is the day's
input repeated 200 times, so these run millions of times, which fits a
saving of hundreds of instructions per try. Any program that tries
`text`, `between`, `pick` or `oneOf` alternatives at many positions gets
the same: `expressions` (−3.4%) is a second parser on the same paths. The
lane's own estimate (1-2%) undercounted the frees and the nested request
cells, as its log entry says.

## Q5: steps and frames

- **Steps:** one more per constant on its first use (the machine's `push`,
  native's `count_step`), once per run. `nat_shaped` 252 → 254 is two new
  constants. Every other test that pins a resource point compares the
  runners at a limit (`resources_run_out_at_the_machines_points`,
  `every_error_exit_frees_the_live_registers`, n3's error exits), and they
  pass. The CLI has no step flag; the user-visible step budgets are
  elaboration's (the `examples/accept` files mentioning steps are kernel
  budgets, untouched by `rt`).
- **Frames:** a constant's first use enters a frame where building the
  constructor took none. A chain of let-bound constants (`p := (..)` then
  `Some p`) is two frames deep on first use. Probe `deep.sw`, a non-tail
  recursion 51 deep whose base case returns `Some (1, On)`, run natively
  with `STITCHWORT_NATIVE_FRAMES`: on main the least limit that runs is 53,
  on the lane 54 (at 53, `E-RESOURCE`, "recursed more deeply than
  allowed", deepest in `Probe.depth`). The default limits are far above
  this, so only a program within a frame or two of the limit at the moment
  it first uses a constant can flip.

  This is the same behaviour every constant has had since SW-7399
  (constant records) and SW-7421 (folded calls), but D3447 covers
  optimisations that *only lower* step, frame or allocation counts. Read
  strictly, a bounded one-time raise is outside it. **Recommendation:
  orchestrator's call, accept**, as the earlier constant passes were; if
  Matt wants it asked, a D question: "a constant's first use may take one
  more frame and step than building the value did; accept? [rec: yes]".
  The alternative, computing a constant whose body is closed data without
  a frame (the machine and native both building it inline on first use),
  would remove the raise for this pass and for SW-7399's constants; it is
  a follow-up, not a fix this lane needs.

## Smaller points

- **Conservative on `Erased`.** The doc says an `Erased` field "keeps the
  constructor where it is, as a hole of a cell would be written", but no
  holes exist yet when this pass runs (TRMC is later), and SW-7421 accepts
  `Erased` as data. Records with a proof field (`Fin`-like values,
  refined records) are therefore never shared. Safe; a possible follow-up
  if a profile shows such values hot. The doc comment should then say
  why, or drop the hole wording.
- **Captured variables** of lambdas bound to globals in the enclosing body
  aren't treated as constants (lambdas get a fresh `env`). Conservative,
  fine.
- **Scoping of `env`** is right: `Let` restores the previous binding, and
  `Match` arms remove and restore the slots their fields bind; there are
  no other binders in a body (lambdas are separate bodies).
- **Determinism:** constants are appended in walk order (globals by index,
  then lambdas); the hash map is only looked up. Kernel terms are
  untouched, so hashes can't move.
- The doc comment of `share_closed_data` has an odd line break ("Equal
  values" alone on a line); cosmetic.

## Tests and probes run

Worktree release binary rebuilt from the branch (the one present predated
the last edit to `opt.rs`), against main's
`~/repos/mdr/stitchwort/target/release/stitchwort`, native (`run`) and
machine (`run --machine`):

- `alias.sw` (constant record updated by reuse; TRMC base case a
  constant; nested `Some (1, On)` in a loop; array `set` on a constant
  list): identical.
- `fail.sw` (constant print request in a loop, `Fail` with constant
  messages): identical, exit 1.
- `flt.sw` (`0.0` / `-0.0`): identical.
- `goal.sw` (open goal in data position): byte-identical.
- `deep.sw`: identical output at default limits; least native frame limit
  53 → 54 (above).
- scan's IR dump and answers on the real input (lane).

Tests (`task test:one`, two threads, nice 19), all pass:

- `stitchwort-rt::it`: `lower::closed_data_built_in_a_body_is_a_constant`,
  `a_record_passed_on_is_not_rebuilt_in_a_loop`,
  `a_pure_use_of_map_has_no_row_dispatch`, `an_effectful_main_with_io`,
  `comparisons`, `text_and_int_natives` (6/6).
- `stitchwort-native::it`: `nat_shaped::nat_shaped_types_agree_on_every_runner`,
  `n1::resources_run_out_at_the_machines_points`,
  `n1::every_error_exit_frees_the_live_registers`,
  `n1::the_allocation_traces_are_the_same`,
  `n3::every_error_exit_frees_the_live_closures` (5/5).

Not run (verifier's): the example kinds, `hash_stability`, the AoC and
library lowering sweeps.

## Follow-ups

1. (Small) Build a constant whose body is closed data without a frame on
   first use, on both runners, so constants never raise the frame or step
   count (this pass and SW-7399's).
2. (Small, optional) Allow `Erased` fields in `share_closed_data`, with a
   test of a record with a proof field, and fix the doc's hole wording.
