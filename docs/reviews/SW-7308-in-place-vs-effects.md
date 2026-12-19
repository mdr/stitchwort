# SW-7308: in-place updates against the effect runtime, a soundness review

Fable paper lane, 19 Dec 2026. Code read at `28ad5f6a4f`; probes run on
main's release binary of 19 Dec 08:31 (SW-7272 and SW-7301 included).
Nothing was built. Labels: **[checked]** read in the code, **[probed]** run
on the reference evaluator, the machine and native code, **[inferred]** my
reasoning, not confirmed.

## Verdict

**Sound: no counterexample found, and the design explains why.** In 37
probe cases across five programs, `run --machine` and `run --native` print
exactly what `run --reference` prints. The cases cover every question in
the brief: arrays, record fields, list cells, records and maps changed in
place around handlers that resume twice or more, never, lazily, after a
`Partial` loop's frames were captured, under state handlers (fused, unfused
and as handler-removal twins), and around failures that are caught and
retried.

The reason is one invariant, and the effect runtime never needed a special
case for it:

> **A value is changed in place only when its reference count is 1, and
> everything a resumption can reach is heap data that holds a count on
> what it captured.** No machine or native frame is ever suspended and
> resumed, so no register is ever seen by two runs of the same code.

Two things come out of the review all the same:

1. **A performance gap, not a soundness one (finding 1, medium).** A state
   handler with another ability outside it (`Fail.toResult (() =>
   State.run …)`, or any `State.run` whose body also prints) copies its
   array state on *every* `State.modify`: 3,000 pushes make 3,000 copies
   and 4.5 million element moves, where the same loop at the closed row
   makes none. `State`'s doc comment promises in-place there.
2. **A test gap (finding 2, medium).** Nothing in the suites pairs arrays
   with resumptions. The effect fuzzer generates no arrays at all, so the
   agreement this review found by hand is not held by any test.

## What the earlier reviews already cover

| Review | Covers | Left for this one |
|---|---|---|
| SW-2393 (reuse across calls), table "Each case in the brief" | Reuse tokens (`CtorReuse`) against closures, multishot resumption, error exits and tail calls. Its argument for multishot ("continuations are lambdas; `Captured` clones") is the one used here. | Arrays (SW-1637 was new then), arrays in record fields (SW-5935, SW-7071, `take_apart`), state handlers, twins, `Partial` captures. |
| SW-2565 (borrow B1), "Effects and continuations" and "Error exits" | Lent registers never reach a closure, an effect operand or a consuming position uncounted; `release_failed` on the machine. | The same for the handler-removal twins and direct entries, which came later. |
| SW-1163 (fresh eyes) | Nothing on effects: it is about the plan and the copy report. | All of it. |
| SW-7304 (native stale registers, today) | The SW-7301 `Forget` fix and every native exit's releases, including twins and effect entry. | Not repeated here; question 3 leans on it. |
| SW-7250 review | That a clause resuming twice, or inside a lambda, is never a Tail clause, so gets no twin. | Whether twins change the in-place story (they don't: below). |

So questions 1 and 3 were answered for *tokens and loans*; this review
extends the answer to arrays, records and the newer runtime paths, and
answers 2, 4 and 5.

## The invariant, and where it is enforced

**I1. In place means count 1.** Every in-place path tests the count first:

- arrays: `prims.rs` `unshared` (`Rc::get_mut`, else a counted copy), used
  by the machine and, through the same Rust helper, by native code
  **[checked]**;
- cells: `machine.rs` `unique` (line 1848) for `Unpack` and `CtorReuse`;
  `native_abi.rs` `unique` (1868) and `n1.rs` `Gen::unique` (5441) for the
  inline paths **[checked]**;
- the effect runtime's own moves (`effect.rs` `Resume::take_unique`,
  `state_step`, `field`, `pair`, `push_pending`) all go through
  `Rc::get_mut` and copy when it fails **[checked]**;
- text has no in-place path at all: `text.rs` never takes a unique buffer
  (finding 3).

**I2. Every reference is counted, except a loan, and a loan can't reach an
in-place path.** On the machine a lent register is a counted clone, dropped
quietly at `Forget` (`machine.rs` `forget`, `still_owned`), so `Rc::get_mut`
on it fails by construction. In native code a loan holds no count; there
`borrow.rs` is the guard: the inference owns every operand of an effect
`Prim`, of a consuming array native, of `TailPrim`, `Pap`, `Closure`,
`Ctor`, `CtorReuse`, `Apply` and `TailApply` (lines 580 to 592), and the
rewrite passes every `Prim`'s operands with no borrowed positions (1237),
so a lent register is `Own`ed (counted) before it gets there. `Unpack` with
a token owns its root (594) **[checked]**; SW-2565 and SW-7304 audited the
rest.

**I3. A resumption is heap data and holds counts.** Computations are trees
with closures (`effect.rs` module comment). Capturing a continuation is
keeping a pointer to the pending list, "which is never changed". A closure
owns its captures, and the body reads one by cloning it: `machine.rs` 1268
(`captures[i].clone()`) and `n1.rs` 4297 (`clone_from` of the capture)
**[checked]**. So while a closure exists, each value it captured has count
at least 2 whenever its body holds it, and the body's change copies.

**I4. No frame is captured.** The effect natives run closures on fresh
frames that finish before they return. The only code that captures
"frames" is the runner's `capture` for handlers over `Partial` loops
(`run.rs` 1087): those are the runner's own `Frame`s, which hold values,
not registers, and `restore` moves them only when the `Capture` is unique
and clones them (raising every count) otherwise (`run.rs` 1125)
**[checked]**.

**I5. A run-time error ends the run.** `E-RESOURCE` (steps, depth), a
refused `%tick()` and `Fail` at `main`'s row all stop the program
(`driver/src/run.rs` 502; `rt/src/run.rs` 789). No construct catches one
and carries on, so no program can look at what an unwound frame held.
`Fail`, `Abort` and a twin's `Raised` are ordinary returned values, not
unwinding **[checked]**.

## The questions

### 1. Multishot: can the second resumption see the first's change?

**No.** By I3, a value live across the operation is a capture of the
continuation closure. The handler holds the resumption while it resumes
the first time (it will use it again), so the closure is shared, and the
body's read of the capture is a clone: count 2, and the change copies. On
the *last* resumption the resumption itself may be unique and is moved
apart (`Resume::take_unique`), but the closure's body still clones its
capture, so that run copies too; nothing can run after it to observe
anything in any case.

Is the count raised at capture? Yes, in both back ends: `Closure` takes
its operands by value (a move at a last use, a clone otherwise), and
`Captured` clones on every read (I3). Natively the same two instructions
compile to `sw_closure` and `clone_from`.

**The handler-removal twins (SW-7250, SW-7272).** A twin exists only for a
convention whose clauses resume last or never (`direct/handlers.rs`, module
comment; the SW-7250 review checked that twice, and inside a lambda, are
refused). So a twin never runs a continuation twice. A multishot handler
*inside* twinned code is "another handler", run as the residual fold on
fresh frames, which cannot reach the twin's registers (I4). The state is an
ordinary slot threaded through plain IR, counted like any other. Direct
entries call a closure's twin with its captures cloned, as an apply does.

**The SW-7301 `Forget` fix** only decides whether a register that was lent
is zeroed. It affects what an exit releases, not what a resumption sees;
SW-7304 found it complete.

Evidence **[probed]**, all three back ends identical:

- `a1`, `a2`: an array, and an array in a record field, made before a
  `pick` that resumes three times, changed in a loop after it, then again
  after a second `pick`: `[36, 66, 39, 69, 42, 72]`.
- `a5`: `Array.modify` with a callback that picks.
- `a7`: a closure owning an array, called three times.
- `e1`: list cells (`CtorReuse`), a record and a `Map` rebuilt after each
  of two picks.
- `c1` to `c7`: a state handler whose state is an array and whose clauses
  resume once, twice (`k 1 (s.set i 50) ++ k 2 (s.set i 70)`), n times
  under a lambda, never, and once per branch, while the body keeps its own
  array across the operations. `d1` to `d7`: the same with `Fail` outside
  (lazy resumption).
- `d1`, `d2` (probe D): the multishot handler over a `Partial` loop that
  changes its array every turn and prints, so the runner's captured frames
  are restored two and three times (I4).

### 2. Unwinding: can a handler or a retry see a torn value?

**No**, for two separate reasons.

*A failure that is caught is not an unwind.* `Fail.stop` builds a `Call`
node that the handler's fold receives; the frames that ran before it have
returned. A value "about to be updated" was either the frame's only
reference, in which case nobody else can look at it, or shared, in which
case the update copied (I1). There is no state between the two.

*SW-7286's `take_apart`* is an IR rewrite (`opt.rs` 1587): it puts a
`match` on the record before the `if`. At run time that is an `Unpack`,
which moves the fields out of a unique cell and clones them out of a
shared one. A caller that still holds the record makes it shared, so its
fields are cloned and the push in the condition copies **[probed]**: in
`b3`, `cond d 5` fails inside its condition after `d.left.push 1`, is
caught, `cond d 2` runs on the same `d`, and `d.left.size` is still 3
afterwards. `b3pure` is the same with the record lent by the caller. If
the record is lent in native code, the `Unpack` has no token and is turned
into `Peek`s (SW-2565), and the push's operand is `Own`ed first (I2).

*A real unwind ends the run* (I5), so a half-updated register is only ever
dropped.

Evidence **[probed]**: `b1` (fail after the change, caller keeps the array,
retries: `[1006, 18, 3]`, the original sum 3 intact), `b2` (three retries,
the last the array's final use), `b3`, `b3pure`, `d3` (a `Fail` caught
around a `Partial` loop, retried on the same array), `b5` (a never-resuming
clause in a twinned state convention, with a transparent `Fail.toResult`
inside it: the state after the abort is the state at the abort).

### 3. Drop order on unwind: double drops, leaks

**Nothing new found; not measured for leaks.** By I5 this is only about
what an error exit releases.

- Machine: `release_failed` (`machine.rs` 412) first forgets each frame's
  lent copies, then clears frames, registers and scratch. A token is a
  register like any other. Safe Rust throughout, so a double drop would
  need the `forget` path to misfire, and that asserts `count > 1`.
- Native: exits release the registers `maybe_full` says may hold a value;
  lent registers are never in that set. SW-7304 audited every instruction
  against it today, with the SW-7301 fix, and found it clean.
- The effect runtime's own cells (`Resume`, `StateRun`, pending lists) are
  `Rc`s dropped by Rust.

**[probed]** One run out of steps mid-recursion with every frame holding
an array and a record that were lent, then changed in place: both back
ends stop with `E-RESOURCE`, exit 2, no crash (probe F, `g.sw`,
`STITCHWORT_WORK_LIMIT=30000000`). That shows no crash, not no leak: leak
checks need an `alloc-trace` build (`trace_refcounts`), which a paper lane
can't make. Finding 2's tests should run under `same_trace`.

### 4. Handler-held state changed by the body

**Sound: the body copies whenever the handler still holds the state.**

- `State.get` is `k st st`: the state goes to the body *and* stays with
  the loop, so the body's change copies (I1). **[probed]** `b4`: the body
  gets the array, bumps its copy, gets it again: the second read is the
  original (`180306`). `b4rec`: the same in a recursive function with a
  `modify` between. `b6`: callbacks under the handler (direct entries),
  each keeping the old and new versions.
- `State.modify f` is `k () (f st)`: the handler's last use of `st`, so
  it is moved into `f` and changed in place where the handler is fused or
  twinned. That is the intended fast path, and it is safe for the same
  reason as any last use.
- The fused loop keeps the state in a Rust variable and takes a jump's
  fields with `Rc::get_mut`, cloning if the `Jumped` cell is shared
  (`effect.rs` `state_step`).
- A state handler inside a multishot one gives each branch its own state,
  and outside gives one state through all branches, as the reference says
  **[probed]** (`a3`, `a4`, `d5`, `d6`, `e2`, `e4`).

It is *slower* than promised in one common shape: finding 1.

### 5. Machine, native and reference

Identical output on all 37 cases (probes A to E), and identical `E-RESOURCE`
on machine and native for the limit probe. `--native` was given, so none
fell back to the machine. Twins were confirmed made for the probes that
meant to use them (`STITCHWORT_DIRECT_SIZES`: `Pb.writer[handled]`,
`Pb.reader[handled]`, `Pb.guarded[handled]`).

## Findings

### 1. An unfused state handler copies its array state on every `modify` (performance, medium)

`State.run` is fused into a loop (and twinned) only at the closed row. With
another ability outside it, the general fold runs, and there every
`State.modify (s => s.push n)` copies the array. Reproducer
(`run --machine --profile`, each shape alone):

```
namespace Ph

import Std (Array, Fail, List, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

def pushes: Nat → {State (Array Nat)} Nat
  | 0 => 0
  | Succ n =>
    State.modify (s => s.push n)
    pushes n

def pushesFail (limit: Nat): Nat → {State (Array Nat), Fail} Nat
  | 0 => 0
  | Succ n =>
    State.modify (s => s.push n)
    if n > limit then Fail.fail "limit" else pushesFail limit n

def main(): {IO} () :=
  let n := hide 3000
  let r1 := State.run (Array.replicate 1 0) (() => pushes n)
  IO.print "h1 ${r1.fst.size}"
  let r2 := Fail.toResult (() => State.run (Array.replicate 1 0) (() => pushesFail n n))
  IO.print "h2 ${r2.map (p => p.fst.size)}"
```

| Shape | Array copies | Elements moved |
|---|---|---|
| `h1`: `State.run` at the closed row | none | 0 |
| `h2`: `Fail.toResult (() => State.run …)`, tail recursion | 3,000 | 4,501,500 |
| `h3`: the same, not a tail call (`1 + pushesFail …`) | 3,000 | 4,501,500 |
| `h4`: `State.run … (() => Fail.toResult (() => …))`, state outside | none | 0 |

So the cost is quadratic in the number of operations, and the array
natives' copies are not charged steps, so a step limit doesn't stop it:
the limit probe's effectful variant ran past 40 s at a 30 million step
limit. It is the *safe* behaviour (something does hold the array), and the
user is told twice (`W-ARRAY-COPY` at the `push`, and the run's closing
note). But `State.sw`'s comment on `modify` says "a unique array or map in
the state is updated in place" with no condition, and
`docs/proposals/state-ability.md` §2 calls the unfused loop "still
linear", which is true of the loop but not of an array held in the state.

Cause **[inferred]**, not confirmed: in the general fold `k () (f st)`
passes the new state through a `bind` continuation that captures it, and
by I3 a closure's body clones its capture, so the state has count 2 while
the next clause runs, even though that closure is called once and never
again. The safety rule of question 1 is what costs the uniqueness here.

Fixes:

- **Now (Sonnet, small):** say so in `State.sw`'s doc for `modify` and
  `State.run`, the guide's State section and `W-ARRAY-COPY`'s page: in
  place only when `State` is the outermost handler of the computation
  (nothing but the closed row outside it); otherwise put `State.run`
  outside the other handler, as `h4` does.
- **The real fix (Opus, a design note first):** either fuse the state
  loop under an outer row, or let a closure that is unique at its last
  call hand its captures over instead of cloning them. The second is the
  general one, and it is safe against multishot *only* as a run-time test
  on the closure's own count at the call (`Rc::get_mut`), never as a
  compile-time "called once" judgement: a resumption that may run again
  holds a count on the pending list and so on the closure, which is
  exactly I3. Any such change should come back through a review of this
  kind, with finding 2's tests in place first.

### 2. No test pairs arrays with resumptions (test gap, medium)

- `crates/cli/tests/extraction/effect_differential.rs`, the effect fuzzer
  that compares the reference evaluator, the machine, JavaScript and
  native code, never generates an array (no mention of `Array` in the
  file), nor a record update around an operation.
- `crates/rt/tests/it/reuse.rs` has `a_handler_resuming_twice_sees_its_own_cells`
  (tokens, as SW-2393 asked); `arrays.rs` has nothing with a handler.
  SW-2565's missing test 4 (a lent value in a closure and in an effect
  operand, resumed twice, under `same_trace`) was not found either.

Fix (Sonnet): add probes A to E below as extract examples or `rt` tests
compared against the reference evaluator and under `same_trace`
(`trace_refcounts` for leaks), and teach the fuzzer's generator one array
and one record-with-array local, changed after an operation. This is the
net that would catch a future capture-moving optimisation (finding 1's
second fix) going wrong.

### 3. Text is never changed in place (note, low)

The ticket lists text among the in-place values. On main there is no such
path: `text.rs` only reads its buffer's count for a check
(`Text::references`), and no text native consumes its argument
(`PrimOp::consumes` is arrays only). Nothing to review; `a6` (a text grown
before and after picks) agrees on all three anyway. If in-place text
append is added, I1 to I3 carry over as long as it goes through a
`consumes` native.

### 4. The soundness argument depends on errors ending the run (note, low)

I5 is what makes question 2's "half-updated frame" harmless without any
unwind-safety discipline in the code generator. A feature that caught a
resource error and went on in the same program (a `try`-like construct, a
tick budget that returns `None` to the program) would not make in-place
updates unsound either, by I1 to I3 (the dying frames' values are just
dropped), but it would make question 3 a live correctness matter (leaks on
every caught error), not an end-of-process one. Worth a line in such a
proposal; nothing to do now.

## The probes

Kept in the lane's scratch folder, which goes with the lane; the shapes
and reference outputs are below so they can be rebuilt as tests. Each is
one file, run with `stitchwort run --reference | --machine | --native`.
Small functions are recursive and inputs go through an identity recursion
(`hide`) so the optimiser neither inlines nor folds them.

| Probe | Case | What it does | Output (all three) |
|---|---|---|---|
| A | a1 | array made, `pick 3`, bumped in a loop, `pick 2`, bumped | `[36, 66, 39, 69, 42, 72]` |
| A | a2 | the same in a record field with `{ b \| cells = … }` | `[3606, 6606, 3906, 6906, 4206, 7206]` |
| A | a3 | `State (Array Nat)` inside the multishot handler | `[39, 69, 42, 72, 45, 75]` |
| A | a4 | the state handler outside it | `[98, 98, 98] [39, 99, 135, 195, 234, 294]` |
| A | a5 | `Array.modify` with a picking callback | `[301, 1301, 402, 1402, 503, 1503]` |
| A | a6 | a text grown around two picks | `[605, 705, 706, 806, 807, 907]` |
| A | a7 | a closure owning an array, mapped over three numbers | `[6, 9, 12]` |
| B | b1 | fail after `set`, caught, retried with the kept array | `[1006, 18, 3]` |
| B | b2 | three retries, the last the array's final use | `Ok 181` |
| B | b3 | SW-7286's shape with `Fail` in the else branch, record kept | `[99, 5, 3, 5]` |
| B | b3pure | the same, pure, record lent | `[53, 5, 3, 5]` |
| B | b4, b4rec | body changes what `State.get` gave it | `[2, 2, 2] 180306`; `[3, 3, 3] 3324` |
| B | b5 | twinned state convention with an aborting clause and an inner `Fail.toResult` | `[9018, 9000014, 10022, 16093, 3]` |
| B | b6 | callbacks under the state handler keeping old and new | `[11, 21, 11] [302, 1312, 2322, 3322]` |
| C | c1 to c7 | array-state handler, clauses resuming 0, 1, 2, n times | e.g. c3 `[7, 5, 54, 8, 5, 74, 8, 5, 54, 9, 5, 74]` |
| C | d1 to d7 | the same with `Fail` outside (lazy) | equal to c1 to c7, in `Ok` |
| D | d1, d2 | multishot over a `Partial` loop, silent and printing | `[2109, 2209, 2209, 2108, 2108, 2208]` |
| D | d3 | `Fail` caught around a `Partial` loop, retried | `Err "over at 4" Ok 24 3` |
| D | d4 to d6 | array-state handler over `Partial`, with picks inside and outside | `[5, 4, 4] 9`; `[10060, 10060]`; `[5, 3, 3] [60, 21]` |
| E | e1 | cells, a record and a `Map` rebuilt after each pick | `[7259050, 6399090, 9263054, 5503094, 5467058, 8507098]` |
| E | e2 to e4 | a cell-rebuilding walk that performs `State` and `Pick` | `[11040, 11041]`; `17 [8, 10, 11, 11]`; `13 [48, 49]` |
| F | g.sw | out of steps with lent, then in-place, values in every frame | `E-RESOURCE`, exit 2, machine and native |

Probe C's handler, the densest case, in full:

```
def resumeAll (k: Nat → Array Nat → {e} List Nat) (s: Array Nat): Nat → {e} List Nat
  | 0 => []
  | Succ n => resumeAll k s n ++ k n (s.set n (100 + n))

def Tally.run (prog: () → {Tally} List Nat): Array Nat → List Nat :=
  handle prog() with
    | return x => s => x ++ [sumArr s]
    | Tally.tick i, k => s => k (s.getOr i 0) (s.set i (s.getOr i 0 + 1))
    | Tally.stop u, k => s => [sumArr s]
    | Tally.both i, k => s => k 1 (s.set i 50) ++ k 2 (s.set i 70)
    | Tally.many n, k => s => resumeAll (i => t => k i t) s n
    | Tally.mixed i, k => s => if s.getOr i 0 == 1 then [7] ++ k 0 (s.set i 9) else k 5 (s.set i 3)

def walk (acc: Array Nat): List Nat → {Tally} List Nat
  | [] => [sumArr acc, acc.size]
  | [code, ..rest] =>
    let got := if code == 0 then Tally.tick 0
      else if code == 1 then Tally.both 1
      else if code == 2 then Tally.many 2
      else if code == 3 then Tally.mixed 2
      else if code == 4 then Tally.stop ()
      else Tally.tick 1
    let acc2 := (acc.set 0 (acc.getOr 0 0 + got)).push code
    walk acc2 rest
```

## What I didn't do

- No leak measurement (needs an `alloc-trace` build) and no `same_trace`
  run: finding 2's tests should have both.
- The JavaScript back end (version arrays) was not looked at.
- Finding 1's cause was not confirmed with a bytecode dump.
- The depth-limit exit (as opposed to the step limit) was not reached: at
  the default limits the probe ran past its timeout, and
  `STITCHWORT_NATIVE_FRAMES=5000` did not stop it before the step limit
  did.
- `n1.rs`'s lowering was read only at the points cited; SW-7304 read all
  of it today and this review relies on that.
