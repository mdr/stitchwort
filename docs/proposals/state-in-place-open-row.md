# In-place updates across operations: state handlers under an outer ability, and every other value a continuation holds (SW-7311)

19 December 2026, Fable, a paper lane with probes. It follows finding 1 of
[the SW-7308 review](../reviews/SW-7308-in-place-vs-effects.md) (a state
handler under an outer ability copies its array state on every `modify`)
and builds on that review's invariants I1 to I5, on
[effect-runtime-option-b.md](effect-runtime-option-b.md) (the state loop
at an open row, designed and not built: D1291, D3918) and on
[handler-removal.md](handler-removal.md) (twins, SW-7250).

Nothing was built. Probes ran on main's release binary
(`30a218ba08`'s tree, binary of 19 Dec), on the machine and on native
code. Labels: **[measured]** a probe's output, **[read]** seen in the
code, **[inferred]** reasoning from those, **[estimated]** a guess at an
effect.

## 0. Summary

**The problem.** The ticket's case is `Fail.toResult (() => State.run …)`:
3,000 `State.modify (s => s.push n)` make 3,000 array copies and 4.5
million element moves, where the same loop with `State.run` outermost
makes none. The probes show it is one case of something wider. **Any
array (or other in-place value) that is live across an operation is
copied at its first change after the operation**, under every handler
that isn't compiled away, on both back ends: a loop that keeps an array
in a local and performs one operation a turn copies the array every turn,
under a user's handler, under `State.run` at the closed row, and at
`main`'s own `{IO}` row (§1.3). Only the code that handler removal turns
into plain code (parsers under `Parse.run`, `Fail` caught nearby) escapes.

**The cause** (§1), confirmed, in three parts:

1. A closure's body reads a capture by copying the reference
   (`machine.rs` 1268, `n1.rs` 4297), while the running frame keeps the
   closure alive. So a captured array has two references for as long as
   the body runs, and its first change copies, even when the closure is
   called exactly once and nothing else holds it. The code after an
   operation is such a closure.
2. `State.run`'s clause for `modify` is `k () (f st)`, which elaborates to
   `bind (k ()) (g => g (f st))`: `f st` runs *inside* that closure, on
   the captured `st`. That is why the handler's own state is hit.
3. At `main`'s row, the runner itself holds a second reference to the
   continuation while it runs it (`run.rs` 861 and 921, two `.clone()`s).

**The change**, in the order to build it:

- **Stage 0, std (orchestrator's call):** write the clause as `let next
  := f st; k () next`. `f st` then runs on the clause's own parameter, at
  its last use. Measured on a copy of the handler: 3,000 copies become
  none, under `Fail.toResult`, tail call or not (§1.2). Two lines.
- **Stage 1, the runner (orchestrator's call):** move the continuation out
  of a unique `Call` node and call it by value.
- **Stage 2, the general fix (D4122):** *a closure that is unique when its
  body reads a capture for the last time hands the capture over instead of
  copying it.* A run-time test of the closure's own count at that read, the
  same test that guards every other in-place path. Multishot handlers are
  safe by the test itself: whatever could run the closure again holds a
  count on it (§3.2).

**What it should do.** Stage 0 alone closes the ticket's case. Stages 1
and 2 make "the array's last use is in place" true across operations
too: in the eight probe shapes of §1.3, 2,000 copies each become none
**[inferred from measured: §3.4]**. Stage 2 should also make closures
slightly cheaper everywhere (no count up and down per capture of a
closure called once) **[estimated]**. Results, messages and proofs don't
change; stage 0 changes `State.run`'s hash.

**Not recommended:** fusing the state loop under an open row (option B)
as the fix. It would fix the handler's state but none of §1.3's shapes,
needs option B's applied-once condition, and is about three Opus lanes.
D1291 and D3918 stand as answered; this note is not D3918's trigger.

## 1. The cause

### 1.1 What the code is

The reproducer is the review's `h2` (`docs/reviews/SW-7308-probes/p7-h2.sw`).
`run --machine --profile`: 3,000 copies, 4,501,500 elements, all in "an
anonymous function" called from `Std.State.run.λ`, by native `Array.push`
**[measured]**.

`STITCHWORT_DUMP_IR=State.run` shows the clause as the machine runs it at
a row with abilities (`Ops`) **[measured]**:

```
%modify(x: v3) =>                                  -- v3 = f, v1 = k
  let v4 = λ21[c0 = …, c1 = …, c2 = v1, c3 = v3](v0) =>      -- v0 = st
    let v1 = apply c2(UnitValue)                    -- k (): lazy, runs nothing
    let v2 = λ20[c0 = c3, c1 = v0](v0) =>           -- captures f and st
      apply v0(apply c0(c1))                        -- g (f st)
    match … { Empty => apply v1(apply c3(v0))       -- the closed row: f st here
              Ops   => %EffectBind(v1, v2) }
  Done(v4)
```

At the empty row `f st` is evaluated in the clause, on the parameter `v0`
at its last use: moved, unique, in place. At a row with abilities it is
deferred into `λ20`, the continuation given to `bind`. When the outer
loop pops `λ20` off the pending list and calls it, `c1` is read with
`Captured`, which clones (`machine.rs` 1268; natively `clone_from`,
`n1.rs` 4297) **[read]**, and the frame's `env` still holds the closure
(`machine.rs` 101, `Frame::env`), so the array has count 2 when
`Array.push` tests it.

Neither of the two guesses in the brief is the holder. The continuation
captures the *old* state, not the new one; and the resumption `k` holds
no reference to the state at all. The closure that captured the state
is, at the moment of the call, the only thing holding it, and it is
itself held only by the frame running it.

### 1.2 The experiment that confirms it

A copy of `State.run` with only the `modify` clause changed **[measured,
machine and native, and equal to `--reference`]**:

```
| St.modify f, k => st =>
  let st2 := f st
  k () st2
```

| Shape, 3,000 pushes | std's clause | this clause |
|---|---|---|
| `Fail.toResult (() => run …)`, tail call | 3,000 copies | none |
| the same, not a tail call (`1 + pushesDeep …`) | 3,000 | none |
| the same, failing at the first step | (not run) | none, `Err "limit"` |
| `run` at the closed row | none | none |

The lowered clause now has `let v1 = apply c0(v0)` in `λ21`, before the
`bind`, and `λ20` captures the new state and only passes it on:
`apply v0(c0)`, a tail call.

This table says two more things. First, **`λ20` was unique when the loop
called it**: its body's read of `c0` is a clone (count 2), the tail call
replaces the frame and drops `env` (`machine.rs` `replace`, 591), and the
next clause found the state unique; had anything else held `λ20`, the
count would have stayed 2 and the push would have copied. Second, the
runtime's own steps (the lazy resumption, `Bind` nodes, `push_pending`,
`pop_pending`) hold nothing extra: they move out of unique cells
(`effect.rs` `pair`, `field`, `push_pending`) **[read]**.

### 1.3 It is not only the handler's state

The same mechanism applies to any closure, and "the rest of the function
after an operation" is a closure. Probe `g` (2,000 turns; each keeps an
array in a local across one operation and pushes after it, as
`askLoop (acc.push got) n`); machine and native agree in every row
**[measured]**:

| | Handler around the loop | Copies |
|---|---|---|
| g1 | a user's handler, `1 + k n` (resumes once, not last) | 2,000 |
| g2 | a user's handler, `k n` | 2,000 |
| g3 | `Fail.toResult`, the operation never performed | none |
| g4 | `State.run` at the closed row (`State.modify` on a `Nat` state) | 2,000 |
| g5 | `Fail.toResult (() => State.run …)` | 2,000 |
| g6 | `{IO}` at `main`, a print on one turn in 2,000 | none |
| g7, g8 | g1 and g2 under `Fail.toResult` | 2,000 each |
| u7 | `{IO}` at `main`, a print every turn | 2,000 |

g3 and g6 are clean because the branch that performs nothing has no
continuation to capture the array. g4 matters most: **even the fused
state loop at the closed row copies a local array of the body's on every
state operation.** The state is in place there; the body's own values are
not.

Probe `u` is the same loops with the push moved to the top of the next
call, so the continuation only passes its captures on in a tail call
(`let acc2 := acc.push got; let next := Ask.ask n; askLoop acc2 next n`)
**[measured]**:

| | Handler | Copies |
|---|---|---|
| u1, u2, u3, u8 | the user's handlers, alone and under `Fail.toResult` | none |
| u4 | `State.run` at the closed row | none |
| u5 | `Fail.toResult (() => State.run …)` | none |
| u6 | `{IO}` at `main`, a print every turn | 1,999 |

By the argument of §1.2, u1 to u5 and u8 show that **the continuation is
unique when it is called on all of those paths** (the general fold, eager
and lazy; the fused state loop's `rest`; a lazy fold inside a general
one), on both back ends. u6 shows that at `main`'s row it is not, and the
code says why **[read]**: the runner takes the continuation out of the
`Call` node with `Cont::Fn(rest.clone())` (`run.rs` 861) and calls it
with `self.m.call(rest.clone(), …)` (921), keeping `cont` until the call
returns.

So there are three holders, each with its own fix: the frame's `env`
during a capture read (§3), the deferred `f st` in std's clause (stage
0), and the runner's clones (stage 1).

## 2. The options

| | Option | Fixes `modify` under an outer ability | Fixes §1.3 | Size |
|---|---|---|---|---|
| A | Fuse the state loop under an open row (option B) | yes, for handlers applied at once | no | about 3 Opus lanes |
| A′ | Handler-removal twins at an open row | yes, where the handler is in view | partly: only code the twin covers | handler removal's later stages |
| B | std: make the new state in the clause (`let next := f st`) | yes, for `State.run` | no | 2 lines |
| B′ | Optimiser: hoist a pure argument out of a `bind` continuation | yes, for any handler written `k v (e)` | no | one IR pass |
| C | A unique closure hands over a capture at its last read | yes | yes, with D | one instruction, both back ends |
| D | The runner moves the continuation | no | u6, u7 (with C) | a few lines |
| E | A handler-specific in-place `modify` protocol | yes | no | new runtime path |

### A. Fuse under an open row (option B, D1291)

The state lives in a Rust variable of the loop, so `f st` is a move. It
is designed in `effect-runtime-option-b.md`, sound only with the
condition of its §4 (the state function applied once, at once; 4d's trick
is unsound at an open row), and was declined on 3 Dec for want of a real
program (D3918's trigger: a fifth of a run in a state handler's round
trip). Against multishot and unwinding it adds nothing to that note's
§4.3. As a fix for this ticket it is the wrong size: it leaves every
shape of §1.3 copying (g4 shows the fused loop itself has the problem for
the body's values), doesn't cover `Partial`, and stage 0 gets the same
copy count for two lines. Its real gain is the per-operation cost (up to
31% on `bump`, a measured bound), which is a different question and
stays behind D3918.

### A′. Twins at an open row

Handler removal's §3.1 lists a handler at an open row as "not a
convention yet". Where it comes, the state is a plain slot and the body
is plain code with no closures, so both the state and the body's locals
are in place: this is why parsers and g3 are clean today. It is the
strongest fix where it applies, but it applies only to handlers in view
whose clauses resume last or never, never to a multishot or stored
resumption, and its fallback (the residual fold) is the general runtime
again. So it narrows the problem and cannot close it; whatever the
general runtime does remains what unknown handlers, callbacks and
fallbacks get.

### B. The clause makes the new state itself (std)

§1.2. Same results: the IR is pure and total, `f: s → s` has no row, so
when `f st` runs is not observable; `let` reduces away in proofs, so the
`State` lemmas should stand as written (the lane rechecks the file).
The one difference in work: if the rest of the computation performs an
outer operation that is never resumed (a `Fail` caught outside), std's
clause never ran that last `f st` and this one has. That is one call of
`f` per abandoned run, on a state that is then dropped.

It fixes std's handler only. A user's state handler written `k () (f
st)` keeps copying until C lands, and the guide would have to say "make
the new state before resuming", a rule about the elaboration of an
argument that no user should need. So B is a stage, not the end state.

### B′. Hoist the argument in the optimiser

`%EffectBind(c, λ[..](g) => apply g(e))` with `e` built from captures
becomes `let x = e; %EffectBind(c, λ[x](g) => apply g(x))`. General for
handlers, but it speculates `e` (run even if the continuation never is),
needs an argument for `Partial` code, and still does nothing for §1.3. C
makes it unnecessary: with C the deferred `f st` runs on a moved capture.

### C. A unique closure hands over its captures

§3. The general fix; the recommendation.

### D. The runner moves the continuation

`run.rs`: take `fields[1]` out of the `Call` node with `effect::field`
when the node is unique (clone otherwise), keep it in `Cont::Fn` by
value, and have `apply_cont` consume it (`Frame::Await`'s `cont` is
already owned when popped). Soundness is I1's: moved only from a unique
cell. The runner's `capture`/`restore` for handlers over `Partial` loops
(`run.rs` 1087, 1125) already clones when shared; a continuation held in
a captured frame is cloned with it, so its count is 2 and nothing moves.
No effect alone on copies (the captures are still cloned by the body);
with C it makes `{IO}` loops clean.

### E. A handler-specific in-place `modify`

A runtime-known `State` whose `modify` the loop performs on a slot it
owns (Koka's and Lean's `StateRef`-like route). It would be a second
meaning for one ability in the runtime, to be kept equal to the library's
handler by tests alone, for a gain B already has. Not pursued.

## 3. Option C in detail

### 3.1 The rule

Today: `Captured { dst, i }` clones capture `i` of the frame's closure.

Proposed: a second instruction, `CapturedTake { dst, i }`, emitted where
no later instruction of the body can read capture `i` (a backward
liveness pass over the body's instructions, to a fixed point, so a read
inside a loop of the body is never "last"). At run time:

- if the frame's closure has count 1, move the capture out, leaving
  `Erased` in its slot;
- otherwise clone, as today.

On the machine that is `Rc::get_mut` on `Frame::env`; natively the
inline count test `Gen::unique` (`n1.rs` 5441) already used for cells,
then a load and a store of `Erased`, or `clone_from`.

In I1's words: *a closure is a cell, and reading its capture for the last
time is unpacking a field*, exactly what `Unpack` does for a constructor
cell (`machine.rs` `unique`, 1848). No new kind of reasoning enters the
runtime; one more path joins the list under I1.

### 3.2 Soundness

The claim to keep is the review's: a value is changed in place only when
its count is 1, and every reference is counted. C moves a reference out
of a closure; it is sound if nothing can read that slot afterwards.

- **Who can read a closure's capture.** Only a frame running its body
  (`Captured`), and the helpers that enter a closure's twin with its
  captures cloned (direct entries, `native_abi.rs` 430). Both need a
  reference to the closure. The IR has no expression for a body's own
  closure (`ir.rs` `Expr`) **[read]**, so the running frame cannot hand
  its closure to anyone. If the count is 1 at the read, the frame's `env`
  is the only reference, so no other frame and no helper can reach the
  slot, now or later; and the body itself never reads it again, by the
  liveness condition.
- **The count is honest.** This rests on I2 for one operand: the function
  operand of `Apply` and `TailApply` is always owned, never lent
  (`borrow.rs` 589: `escape(marks, s, f, Reason::Stored)`) **[read]**. So
  a caller that will use the closure again holds a count of its own while
  the callee's frame holds another: the test fails, the capture is
  cloned. `List.map f xs` calling `f` once per element is this case.
- **Multishot.** A continuation that may run again is reachable from
  something: a `Resume`, a `StateK`, a pending list, a stored
  computation, the runner's captured frames. Each holds a count on the
  closure, directly or through a cell; and a closure is taken out of a
  shared cell only by cloning (`pair`, `field`, `pop_pending`,
  `take_unique`, `restore`), which raises its count to 2. So on every run
  but the last the test fails and the body clones, as today. On the last
  run the closure may be unique and its captures move; nothing can run it
  again, because nothing refers to it. This is the review's condition
  ("only as a run-time test on the closure's own count at the call,
  never as a compile-time 'called once' judgement"), with the test at the
  read rather than the call, which is stronger: a count can only fall
  between the two, and it falls only when another holder lets go.
  I3 becomes: *a resumption that can still be run holds counts on its
  closures, so their captures are cloned; a closure nobody else holds
  gives its captures to its one remaining run.*
- **Unwinding.** By I5 a run-time error ends the run: the half-emptied
  closure is dropped with its frame (`Erased` slots drop as nothing). A
  caught `Fail` is a returned value: the frames that ran have returned,
  and a closure whose captures were taken was unique, so it died with its
  frame and no retry can call it. A retry calls another closure, or the
  same one through a count, in which case nothing was taken.
- **Leaks and double drops.** A moved capture is owned by its register
  and released by the existing exits; the slot holds `Erased`. On the
  machine this is safe Rust. Natively the exit paths release registers,
  and `drop_env` drops a closure whose slots may be `Erased`, as
  `drop_words` already meets in cells emptied by `Unpack`.

What must be audited in the build's review, because a paper lane can't:
every place native code enters a lambda's body (known-lambda calls,
`apply_target`, the effect helpers, direct entries) holds a count on the
closure for the frame, not a loan; and no helper keeps a raw pointer to a
closure's captures across a call into its body.

### 3.3 Cost

One compare and branch at each last read of a capture **[read: the same
sequence as `Gen::unique`]**. Against it, when the closure is unique: no
count increment at the read and no decrement when the closure is dropped,
per capture. Continuations are almost all unique at their call (§1.3's
`u` probes), so effectful code should come out slightly ahead; a callback
called many times pays the failed test and nothing else **[estimated; the
plan measures it before the native half is built]**. Bytecode grows by
nothing (one instruction replaces another); native code by a few
instructions per last read.

### 3.4 Gain

- The ticket's case without stage 0's rewrite: `λ20`'s `c1` is its last
  read, `λ20` is unique (§1.2), so `f st` gets the array at count 1.
- g1, g2, g4, g5, g7, g8: the continuation is unique at its call (u1 to
  u5, u8), the push is at the capture's last read: none of the 2,000
  copies remain **[inferred from measured]**. u7 and u6 need D as well.
- Everything else that is updated in place at count 1: record fields and
  list cells rebuilt after an operation reuse their cells (`CtorReuse`)
  instead of allocating; a `Map` kept across an operation likewise.
- User state handlers, `Emit.fold`-style handlers whose clause computes
  the next state in the resumption's argument, callbacks that capture an
  accumulator and are called once.

What it doesn't change: parsers under `Parse.run` and other twinned code
(already plain code, no closures); `State.get` followed by a change (the
handler still holds the state, rightly: `modify` exists for that); the
JavaScript back end (version arrays, not counts).

Where it matters in the repo today **[read: one grep]**: `aoc/` and
`games/rogue` call `State.run` in two files, one a test; so, as for
option B, the repo's programs are not waiting on this. The case for it is
the promise in the guide ("the array's last use" is in place) holding
when a loop also prints, fails or counts, which is the first thing a new
program does, and which today fails without a way for the user to see why
(`W-ARRAY-COPY` points at the `push`, not at the operation before it).

### 3.5 Trusted base

None of this touches the kernel, the elaborator or any proof: stage 0 is
a library definition (rechecked by the kernel like any other), the rest
is the machine and native code, compared against the reference evaluator
by the existing tests. What changes is the invariant the runtime's
in-place updates rest on (I3), which is why the build ends in a review
and has the review's missing tests first.

## 4. Plan

Estimates are agent time.

| Stage | What | Who | Est. |
|---|---|---|---|
| 0 | std: `State.run`'s `modify` clause makes the new state before resuming. Test: `h2` as an `rt` or extract test with an array-copy count of 0 (fails today with 3,000); the closed-row jump count pinned unchanged (`state_handlers_run_as_a_loop_where_they_fit`); `check --std` of `State.sw`. SW-7310 (the docs ticket) then says what is true after this stage: the *state* is in place under any handler; a *local* kept across an operation is not yet. | Sonnet | 20 min |
| 1 | Runner: move the continuation (option D). Test: u6 rewritten with the push first has 0 copies (1,999 today). | Sonnet | 20 min |
| 2 | SW-7312 (tests pairing arrays with resumptions, the fuzzer's array local), already filed, **before stage 4**. Add this note's `g` and `u` probes as copy-count tests marking today's numbers. | Sonnet | 40 min |
| 3 | Pilot on the machine only: `CapturedTake` with the liveness pass, behind `STITCHWORT_CAPTURE_TAKE`, plus two counters (reads that moved, reads that cloned). Report: copies on `g`, `u` and `h2` against §3.4's prediction, the moved share on the effect benchmark and one AoC day, machine instructions before and after. **Stop here if a predicted zero isn't zero**, and say which holder was missed. | Opus | 45 min |
| 4 | Native: the same instruction in `n1.rs`, with the audit of §3.2's last paragraph; switch on by default; `examples::soundness` and SW-7312's tests under `same_trace`. | Opus | 60 min |
| 5 | Review of stages 3 and 4 against I1 to I5 as revised in §3.2. | Fable, paper | 30 min |
| 6 | Docs: the guide's rule in short (06, "The rule in short") gains "also across an operation"; `State.sw`'s comment; `arrays.md` §6. | Sonnet | 15 min |

Stages 0 and 1 are independent of the rest and of each other. Stage 3
is the pilot that compares prediction with outcome before the native
half is written.

Follow-ups this note doesn't design: partial applications (`Fun::Pap`)
clone their held arguments at the call in the same way; and
`W-ARRAY-COPY`'s message for a copy caused by an operation, once C makes
that rare.

## 5. Decisions

**Orchestrator's call** (results identical, no trust question): stage 0
(std clause), stage 1 (the runner), stage 2 (tests), and leaving option B
where D1291 and D3918 put it.

- **D4122: build option C, a unique closure handing over its captures
  (stages 3 to 6)?** *The problem:* an array kept across any operation is
  copied at its next change, every turn of a loop, under almost every
  handler and at `main`'s `{IO}` row (2,000 copies in 2,000 turns in each
  of eight probe shapes). *The change:* the runtime moves a capture out
  of a closure when the closure's count is 1 at the capture's last read,
  on the machine and natively. *What it should do:* those copies go to
  none (inferred from measured probes; stage 3 checks it before the
  native half), with results unchanged. It is Matt's because it rewrites
  one of the five invariants (I3) that SW-7308 found in-place updates
  sound by; a mistake there is silent data corruption, not a crash. The
  safeguards are SW-7312's tests first, a pilot with a stop rule, and a
  Fable review. [rec: yes. If D4122 is taken on the decisions page,
  renumber.]

## 6. What I didn't do

- No build, so option C's numbers are inferred: the `u` probes show the
  continuation unique at its call, not that `CapturedTake` then finds
  count 1 at the read on every path (stage 3 measures it).
- The native entry paths into a lambda's body were not read end to end
  (§3.2's audit list).
- Whether stage 0's clause still gets its jump at the closed row was not
  measured directly (no jump counter in a release run); the probe shows
  no copies and the right results there, and fusion follows `let`s
  (`fusion.rs`, module comment).
- No profile of a real program: the claim about the repo is one grep.

The probes (`h2`, `q1`, `q2`, `g`, `u`) are in the lane's scratch folder
and are small enough to rebuild from §1; stage 2 turns `g` and `u` into
tests.
