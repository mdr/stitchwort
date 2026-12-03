# Effect runtime option B: state-handler loops at an open row (SW-555)

SW-555, 3 Dec 2026, Fable, paper lane (no builds or runs). It answers the
question left open in [effect-runtime.md](effect-runtime.md) §9.11
(D1291): should a state-passing handler run as a loop when other abilities
pass through it, as it already does when none do? It builds on §9.2 (why
lazy resumption is sound) and §9.7 (stage 4d, the loop at the empty row)
of that note, on [tail-resumptive-handlers.md](tail-resumptive-handlers.md)
§2 and [operations-in-place.md](operations-in-place.md) §4 (what other
systems do, with sources), and doesn't repeat them.

Claims are marked **[read]** (seen in the code, with file:line),
**[measured]** (an earlier note's measurement, cited), **[inferred]**
(worked out from the code, not run) or **[estimated]** (a guess at an
effect, with the reasoning). Nothing here was run.

## 0. Summary

**The problem.** A handler that carries a state, such as std's
`State.run`, `Emit.fold` or a counter, is written once for any
surrounding abilities (`{State s | e}`). Used in pure code, it runs as a
tight loop with the state in a variable (stage 4d). Used inside anything
else (`IO`, `Fail`), the same handler takes the general route: for every
`get` or `put` the runtime builds a closure holding the state, a suspended
resumption and two `Bind` nodes, and an outer loop takes them apart again.
On the one program where this was measured, the `bump` loop of
`bench/native/effects.sw`, an operation costs 17,677 instructions at an
open row against 12,240 at the closed row, natively
([native-only.md](native-only.md), "NO4" table) **[measured]**.

**The change (option B).** Where a state handler is made and given its
first state in one step (`let run := handle …; run init`, which is how
every such handler in std is written), run it as one loop with the state
in a variable, at any row. An operation of another ability leaves the loop
as it does today, carrying the state with it, and comes back into the
loop when it is answered. Everything else a clause might do with its
resumption keeps today's path.

**What it should do.** About 9 fewer heap allocations and 4 fewer frames
per state operation **[estimated, §5]**, and up to 31% fewer instructions
on `bump` under `{IO}` (the closed-row figure is the bound) **[measured
bound]**. No result, message, proof or hash changes.

**Is it sound?** Yes, with one condition that 4d didn't need and that the
design must enforce (§4): the loop may only stand for a handler *whose
state function is applied once, at once*. A state handler at an open row
that hands its function back unapplied must stay on today's path, and so
must every resumption a clause uses in any other way. 4d's own trick (the
fold answers "here is the state's function" before running anything) is
**unsound at an open row**, and §4.2 gives a four-line program that tells
the difference.

**Recommendation: don't build it now.** No program in `aoc/` or
`games/rogue` runs a state loop where option B would apply (§1): AoC
writes no handlers, its one `State.run` is at the empty row, and the
roguelike's handlers run under `Partial`, which option B doesn't cover.
The only program that pays is the benchmark. The design below is the one
to build when a real program does pay; the trigger is in D3918. A smaller
gap found on the way probably matters more today: a handler with *two*
state parameters (`IO.simulate`, used by AoC's and the roguelike's tests)
isn't fused even at the empty row (§7, ticket 1).

## 1. What is built, what is left, and who pays today

Since §9.11 was written (Oct 2026) **[read]**:

| Work | State | Bears on option B? |
|---|---|---|
| Stage 4d: the state loop at the empty row | built, `crates/rt/src/fusion.rs`, `EffectOp::FoldState`/`FoldStateComp` (`crates/rt/src/effect.rs:61-67`) | The loop option B extends. Still empty-row only: `StateFusion::carrier` accepts `Comp NoOp NoRes (S -> R)`, `CompIn Empty (S -> R)` and a bare `S -> R`, nothing else (`fusion.rs:246-270`) |
| §9.11 A (arguments on the register stack) | built | No |
| Compiled handler dispatch (tail-resumptive option C) | built, `crates/rt/src/dispatch.rs` | The fused dispatch already takes `jump` and `s` (`dispatch.rs:27-32`) |
| Forwarding clauses skipped (operations-in-place stage B) | built, `EffectOp::FoldForwarding`, `effect.rs:68-73`, `:578-590` | Yes: its table of forwards is what an open-row loop needs to tell its own operations from the others |
| Operations in place, stages C to F | stopped (D3430); stage F was "open-row state handlers in place" | That was the other way to do this; §3 compares |
| Native runs lazy resumptions itself (NO4) | built | Moved the numbers: `bump` at an open row fell from 26,456 to 17,677 instructions |

So no part of option B is built. The clause classifier says so itself: "an
unfused fold whose clauses return a function of a state (an open-row state
handler, say) has `k` under that function's lambda, so its resuming clauses
are General here, as they are for the runtime today"
(`crates/rt/src/clauses.rs:26-29`) **[read]**.

**Who pays.** I looked for every state-passing handler used at a row that
isn't empty **[read, by grep over `aoc/src`, `games/rogue/src` and std]**:

- **AoC** writes no handlers of its own. Its one use of a state handler,
  `Std.State.run seen (() => reached.filter firstSight)`
  (`aoc/src/Aoc/Year2024/Day21/Tests/Examples.sw:118`), is at the empty
  row, where 4d already applies.
- **The roguelike** is the nearest real case. Its random numbers are a
  `State` of the seed: `withSeed seed prog := Std.State.eval seed prog`
  (`games/rogue/src/Rogue/Random.sw:21`), used as `Terminal.toIO (() =>
  withSeed seed (() => playGame (newGame())))`
  (`games/rogue/src/Rogue/Rogue.sw:28`). Both `State.run`
  (`crates/elab/src/std/State/State.sw:51-58`) and `Terminal.toIO`
  (`crates/elab/src/std/Terminal/Terminal.sw:177-191`) are state handlers
  at an open row, so every random roll and every key and frame takes the
  general route. But the game loop is `{Terminal, State Nat, Partial}`
  (`Rogue.sw:35`), and a handler around partial code is a different fold
  (`foldD`, over a `Delay`), which neither 4d nor option B touches. It
  also performs one roll a turn and waits for a key, so nothing there is
  hot.
- **Tests** run whole programs through `IO.simulate` (four AoC test files,
  `games/rogue/src/Rogue/Tests/PlayThrough.sw:67-76`). That is the empty
  row, and a different gap (§7, ticket 1).
- **The benchmark**, `bench/native/effects.sw`: `Counter.from 0 (() =>
  bumps n 0)` under `{IO}`. This is where §9.11's numbers come from.

std offers the shape for others to use: `State.run`, `State.eval`,
`State.exec`, `Random.run`, `Emit.fold`, `Emit.toListIn`
(`crates/elab/src/std/Emit/Emit.sw:53-68`), and `State.sw`'s own docs
describe using it with `Fail.toResult` outside. A program that parses with
`Fail` and counts with `State` in one total loop would pay. None in the
repo does yet.

## 2. How a state operation runs today at an open row

Take `Counter.from` from the benchmark (`bench/native/effects.sw:10-15`):

```
def Counter.from (init: Nat) (prog: () → {Counter | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return x => s => x
      | Counter.bump u, k => s => k s (s + 1)
  run init
```

The kernel sees a fold over the computation tree
(`crates/elab/src/std/core/Effect.sw:12-22`). Its result is itself a
computation in `{e}` that gives the state's function, and `run init` is a
`bind` of that with `f => f init`. Each clause is `Done` of a function of
the state, and `k s (s + 1)` inside it is `bind (k s) (f => f (s + 1))`
**[inferred from `crates/elab/src/effects.rs:15-31` and §9.11's counts;
stage 0 below prints the term to confirm]**.

At run time with `e = IO`, one `bump` does this **[read:
`crates/rt/src/machine.rs:932-983`, `:1017-1037`, `effect.rs:907-921`]**:

1. The handler's loop meets `Call bump rest`, makes a lazy resumption `k`
   (one allocation) and calls the clause.
2. The clause returns `Done (s => …)`: a closure (two blocks) and a `Done`
   cell. That is the fold's result, so it goes back to the *outer* loop,
   which pops the waiting `f => f s` (a boxed `EffRet`) and applies it,
   which applies the closure to the state.
3. In the closure, `k s` is lazy: it builds `Bind (Done s) r` (three
   allocations), and `bind` wraps that with a new `f => f (s + 1)` closure
   (two blocks) in a second `Bind` node.
4. The outer loop steps through both `Bind`s and the `Done`, pops `r` (an
   `EffRet`), and `r` starts the handler's loop again from `rest s`
   (another `EffRet`).

That is about 13 allocations, 4 extra outer-loop steps and 4 or 5 frames
for the state's round trip **[estimated by reading; §9.11's table counted
4 `Bind` nodes and 1 lazy resumption per `bump`, which fits]**. At the
empty row the same clause is `jump s (s + 1)`: a `StateK`, a boxed
`Ret::Step`, the `Jumped` value and one `EffRet` (4 allocations, one
frame), and the loop goes on (`machine.rs:984-994`, `:1069-1099`)
**[read]**.

## 3. The designs

### B. The applied state loop (the design, if built)

**Recognition** (in `fusion.rs`, on the checked term, in the backends'
lowering; no elaborator, kernel or hash change, as for 4d). Three things
must all hold:

1. *The site.* The fold is the first argument of a `bind` whose
   continuation is `f => f s₀`, with `f` not free in `s₀`: `bind (foldComp
   done step c) (f => f s₀)`, in whichever spelling the row gives it
   (`bind`, `bindIn e`, `bindDv d e` around `foldCompD d e`;
   `Effect.sw:218-221`, `:354-383`). A fold not applied this way is left
   alone.
2. *The clauses.* Each operation clause is `x, k => Done (s => body)`
   (`doneIn e`, `doneD d e`), as 4d requires at the closed empty row
   (`fusion.rs:281-331`).
3. *The forward.* The generated forward of the other abilities is one the
   stage B classifier can read as renaming rules (`Skips.rules`,
   `effect.rs:603-619`), so the loop can forward without calling it.

**The rewrite.** In each clause body, `bind (k v) (f => f s′)` in tail
position (through `let`, `if`, `Decidable.elim` and inlined `match`es:
`StateFusion::tail`, `fusion.rs:346-470`) becomes `jump v s′`. This is the
open row's spelling of the `k v s′` that 4d rewrites. The same shape as the
last step of a `bind`'s continuation (a clause that performs an outer
operation first, as `Terminal.toIO`'s do) becomes `jumpLater v s′`
(stage 3). Every other `k` is untouched.

**The loop.** A new native, `FoldStateIn`, takes the divergence index, the
row, the original `done` and step, the rewritten step, the computation and
`s₀`. It runs the existing loop (`eff_run`) with the state in the loop's
variable:

| The loop meets | It does |
|---|---|
| `Done x`, nothing pending | `bind (done x) (f => f s)`: for a return clause `x => Done (s => e)` a direct call. The result is the loop's result |
| its own operation | calls the rewritten clause with `o`, a real `k`, `jump` and `s`, as 4d does. A `Jumped v s′` back: go on from `rest v` with `s′`, on no new frame. Anything else is the loop's result |
| another ability's operation | the result is `Call o′ r`, with `o′` renamed by the forward's rules and `r` a resumption that holds the state: `r y` re-enters the loop from `rest y` with `s`. This is stage B's `skipped` (`effect.rs:878-899`) with one more field |
| `jumpLater v s′` (inside a continuation the outer loop runs) | gives `Bind (Done s′) r`, with `r` re-entering the loop from `rest v`: one suspended node, as a lazy resumption is today |

**The real `k`** handed to a clause is today's lazy resumption of today's
unfused fold: `Fun::Resume(true, …)` over a `Handler::Fold` built from the
*original* `done` and step. The handler record keeps both. A clause that
uses `k` in any way but the two recognised ones gets exactly what it gets
now, and the rest of that computation then runs on today's path.

**At run time** the native tests its two indices: `MayDiverge` runs the
library's `foldCompD` as now (partial code is not attempted); an `Empty`
row runs the same loop, where no forward can happen.

**JS.** `effStateLoop` (`crates/js/src/effect.rs`) would get the same two
additions. JS is correct without them, so it can wait (D3919).

### A0. Do nothing (recommended for now)

Today's path is correct, linear and stack-safe. The cost is a constant
factor on a shape no real program has in a hot loop (§1).

### F. In place, Koka's way (operations-in-place stage F)

Run the state clause where the operation is performed, with the state in a
handler entry beside the frames. It would save more (no `Call` node, no
loop step at all), and it needs the whole of operations-in-place stages C
and D first: entries, the consumer link, the aimed unwind. Those were
stopped at D3430. Option B gets the state part of the gain inside the tree
runtime, with an argument that is one page.

### O. One-shot continuations or CPS (OCaml 5's or Effekt's way)

Decided against in D1162 (effect-runtime.md §9.1.8): Stitchwort's
resumptions are multi-shot values, and proofs reason about the tree.
Nothing here reopens it.

### How other systems handle a state handler under other effects

The sources are quoted in the two notes named at the top; this is only
what each means for option B.

- **Koka** runs a tail-resumptive `get`/`put` in place through evidence
  passing, and its cost doesn't depend on the handlers around it (Xie and
  Leijen, ICFP 2021, §2.6 and §5,
  [PDF](https://www.microsoft.com/en-us/research/uploads/prod/2021/08/genev-icfp21.pdf);
  tail-resumptive-handlers.md §2). That is design F. Its warning carries
  over: the optimisation was "surprisingly subtle to get correct", and
  their first version was unsound for a resumption used out of place.
  §4.2 is the same kind of trap.
- **OCaml 5** has no fast path for state: every operation switches fibers,
  one-shot (Sivaramakrishnan et al., PLDI 2021,
  [arXiv](https://arxiv.org/abs/2104.00250), §5.4 and §6.3). An operation
  passing through a state handler costs one link, as option B's forward
  does.
- **Lean 4** has no handlers. `StateT σ m α` is `σ → m (α × σ)`
  ([State.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Control/State.lean)),
  and `do` blocks with `let mut` are translated into it (Ullrich and
  de Moura, ICFP 2022, [do.pdf](https://lean-lang.org/papers/do.pdf);
  [state-ability.md](state-ability.md) "Lean 4"). The state is a function
  argument from the start, under any monad `m`. Option B's loop is that
  function, recovered from a handler: `run c s` in §4.1 has `StateT`'s
  type.
- **Eff** compiles handlers away by source-to-source rewriting and
  function specialisation where the handler is known (Karachalias,
  Koprivec, Pretnar, Schrijvers, OOPSLA 2021; operations-in-place.md §4).
  **Effekt** passes handlers lexically as capabilities, so its state is
  never behind a search (Schuster, Brachthäuser, Ostermann, ICFP 2020;
  same section). Both decide at compile time, as option B's recognition
  does, and both rely on the handler being visible at the operation,
  which Stitchwort's dynamic handlers don't give.

## 4. Soundness

Option B changes only the untrusted runtimes. The kernel still checks the
fold over the tree; `State.putGet`, `State.runThen` and the rest
(`State.sw:74-113`) are statements about that term and are checked by the
kernel's own evaluator, never by the machine. So no proof can become wrong.
The question is the usual one for the runtime: does what runs give the
value the tree gives? Today that rests on §9.2's argument and on the
differential tests against the reference evaluator. Option B adds one
equation to the argument and needs its cases added to those tests.

### 4.1 The invariant: applied at once

Write `F c` for the tree's fold, `foldComp done step c`. At a row with
abilities it is a computation that yields the state's function. Define

```
run c s  =  bind (F c) (f => f s)
```

**Invariant.** The loop at computation `c` with state `s` stands for
`run c s`, and for nothing else. Every `F c` that isn't applied this way is
today's fold.

From the definitions of `foldComp`, `bind` and `handlePlus`
(`Effect.sw:19-36`, `:171-176`), `run` satisfies three equations, and they
are the loop's three cases:

```
run (Done x) s                  = bind (done x) (f => f s)
run (Call o rest) s, o its own  = bind (clause o (y => F (rest y))) (f => f s)
run (Call o rest) s, o another  = Call o′ (y => run (rest (reply y)) s)
```

- *End.* The first line is what the loop evaluates.
- *Own operation.* With the clause `Done (s => body)`, the second line is
  `body` at `s`, by `bind (Done x) k = k x`. Where `body` ends in `bind (k
  v) (f => f s′)`, with `k y = F (rest y)`, that is `run (rest v) s′` by
  the definition of `run`: the jump.
- *Another ability's operation.* The tree gives `F (Call o rest) = Call o′
  (y => F (rest (reply y)))`, and `bind (Call o′ q) h = Call o′ (y => bind
  (q y) h)` moves the application inside. The state `s` rides in the
  resumption, unchanged. The elaborator's row mappings reply with the
  answer as it is (`effect.rs:603-610`), so `reply` is the identity there.
- *`jumpLater`.* `Bind (Done s′) r` with `r s = run (rest v) s` is `run
  (rest v) s′` by the same `bind` law, suspended as §9.2's lazy resumption
  is.
- *Pending continuations.* The loop's pending list is handled as in every
  other fold (§9.1.1); nothing about it is new.

`Comp` is an inductive type, so the three equations determine `run` by
induction on `c`.

### 4.2 Why the site matters, and why 4d's shortcut doesn't carry over

At the closed empty row, 4d answers the fold at once with `Done` of the
state's function (`state_fn`, `effect.rs:523-528`). That is right there because a
computation with no operations is always `Done`. At an open row it is
wrong. `F c` performs the other abilities' operations that come before
the handler's first own operation *before* it yields the function, and a
program can see that:

```
def start (prog: () → {Counter, IO} a): {IO} (Nat → {IO} a) :=
  handle prog() with
    | return x => s => x
    | Counter.bump u, k => s => k s (s + 1)

def main(): {IO} () :=
  let f := start (() => (IO.print "a"; Counter.bump()))
  IO.print "b"
  f 0
```

(A sketch, not checked.) The tree prints `a` then `b`. A fold that answered `Done (s => loop)` would
print `b` then `a`, and applying `f` twice would print `a` twice. The same
holds inside a clause: `let f := k v; IO.print "x"; f s′` is not `k v s′`.

So the loop is used only where the function is applied in the same `bind`
that receives it. There, by `bind`'s second equation, the early operations
and the late ones are one computation in one row, and no consumer can tell
the layers apart. That is the first recognition condition, and the reason
the real `k` must be today's resumption and not a function that starts the
loop.

### 4.3 The cases that might worry

- **Another handler outside that resumes twice** (`Each.collectIn` around
  `State.run`). The forwarded operation's resumption holds the state as a
  value; each call starts its own loop activation from that state. This is
  the tree's `y => run (rest (reply y)) s` called twice. The state
  variable belongs to one activation (`EffRet`'s field, moved along:
  `machine.rs:895-900`, `:1084-1094`) **[read]**, and a shared resumption's
  fields are copied, not moved (`effect.rs:428-440`), so a uniquely held
  array in the state is not updated in place under a second holder.
- **Another handler outside that never resumes** (`Fail.toResult` around
  `State.run`). The resumption is dropped and the state with it. `State.sw`
  documents this as the meaning ("with `Fail.toResult` outside, it is
  lost", lines 27-30).
- **A handler inside.** Its operations never reach the loop; operations it
  forwards arrive as ordinary `Call`s.
- **Two handlers of the same ability nested.** An operation is the loop's
  own by its `L` tag and another's by `R` (`handlePlus`), as today.
- **A clause that performs an outer operation, then resumes.** Its tail is
  under a `bind` continuation. Before stage 3 it keeps the real `k` and
  leaves the loop for the rest of that computation: correct, and no faster
  than today. With stage 3 it is `jumpLater`.
- **`k` not last, twice, stored, or in the next state** (`k v [k, ..s]`).
  The real `k` is today's, so §9.2 covers it unchanged.
- **The return clause performs before giving its function.** Covered: the
  loop evaluates `bind (done x) (f => f s)` as written.
- **A row that is `Empty` at run time, in generic code.** `CompIn Empty t`
  is `t`, `bindIn Empty` is application, and no forward can occur: the
  same loop, returning plain values.
- **Partial code** (`MayDiverge`). Not attempted: the native falls back.
- **Limits** (D2543). Fewer frames are entered and fewer loop steps run,
  so a run uses fewer steps; a program that finished can't newly run out.
  A jump adds no frame, and every re-entry is suspended, so depth doesn't
  grow with the number of operations **[inferred]**. Error kinds and texts
  don't change.
- **Recognition must be exact.** A site or tail misread is a wrong answer,
  silently. The recogniser's tests list shapes and what each is taken as,
  as `state_handlers_run_as_a_loop_where_they_fit` does
  (`crates/rt/tests/it/effect_runtime.rs:419`), and include §4.2's
  program.

### 4.4 What changes that isn't output

Effect counts and allocation traces (in the machine and native code
alike, through `effect.rs`'s shared leaves), and the count expectations
tests pin. Nothing else.

## 5. Cost model

All **[estimated]** from reading the code in §2, except the measured
bound.

| Per own operation, open row | Today | Option B | Saved |
|---|---|---|---|
| heap allocations for the state's round trip | about 13 | 4 | about 9 |
| frames entered | 4 or 5 | 1 (the clause) | 3 or 4 |
| outer-loop steps | 4 | 0 | 4 |
| `Bind` nodes | 2 | 0 | 2 |
| lazy resumptions | 1 | 0 | 1 |

Per forwarded operation: about 2 allocations saved (no `Bind` node around
the fold's result, no continuation popped to re-apply the state), and one
word more in the resumption.

**Measured bound.** The same handler at the closed row is 4d's loop:
12,240 instructions per `bump` against 17,677 at `{IO}`, natively; on the
machine 16,951 against 26,456 (native-only.md, NO4 table) **[measured,
Nov 2026]**. Option B's loop does one more test per operation (own or
other), so expect a little under 31% natively and 36% on the machine for
`bump`, and nothing for `ask` or any handler without a state.

**Benchmark for a later lane.** `bench/native/effects.sw`, `bump` alone at
the open row, instructions per operation between 100,000 and 1,000,000
operations, as §9.11 and native-only.md measure it; and the counts per
element for a new `Counter.numberIn` under `Fail.toResult` case beside the
existing ones in `effect_runtime.rs`. A second program worth adding first:
`State.run` under `Fail.toResult` over a list, which is the shape a real
user would write.

## 6. Decisions for Matt

- **D1291 (restated): build option B, the state loop at an open row?**
  [rec: not now. It is sound and about three lanes of Opus work, for up to
  31% on a benchmark and nothing on any program in the repo today. Keep
  this note as the design.]
- **D3918: what reopens it?** [rec: a real program (an AoC day, the
  roguelike, a tool) whose profile shows a fifth or more of its run in a
  state handler's round trip at an open, total row. Until then SW-555
  closes as "designed, not built". Without a trigger the question stays
  open on the board for another month.]
- **D3919: if it is built, does JS get it too?** [rec: machine and native
  first, JS only if a JS measurement asks for it. JS is correct without
  it, and stage C of operations in place left JS untouched in the same
  way (operations-in-place.md §12).]

D3920 and D3921 aren't used.

## 7. Tickets to file

Independent of D1291, in this order:

1. **Fuse state handlers with more than one state parameter at the empty
   row.** `IO.simulateWith`'s clauses are `ins out => k v ins′ out′`
   (`crates/elab/src/std/core/IO.sw:75-87`); `fusion.rs` takes one state
   lambda and looks for `k v s′` (`fusion.rs:325-362`), so this handler
   has no jump and isn't fused **[inferred; the stage A census agrees:
   "`IO.simulateWith` … all General", operations-in-place.md §10]**. Every
   `IO.simulate` test in AoC and the roguelike's play-through tests run
   through it, on the eager fold that nests a frame per operation. First
   step: pin it with a jump count. Opus (generated backend terms), 60-90
   min. Tests: `state_handlers_run_as_a_loop_where_they_fit`, new `--
   run:` lines in `examples/extract/effect-state.sw` checked by
   `run_lines_agree_with_the_reference_evaluator` (rt and cli).
2. **Docs rows.** `docs/proposals/README.md` gets a row for this note and
   effect-runtime.md's row loses "option B open" once D1291 is answered.
   Orchestrator, 5 min.

Only if D1291 becomes yes, in this order (SW-555 becomes the parent;
operations-in-place stage F is absorbed):

3. **Stage 0: measure and print.** Re-measure `bump` at the open and
   closed rows on current `main` (the verifier or Overmind runs it, not a
   lane), and print the lowered term of `Counter.from` and `State.run` to
   confirm the site's spelling (`bindDv d e (foldCompD …) (f => f s₀)`)
   and which fold a handler with a divergence index gets at a row with
   abilities. Sonnet, 30 min. Stop if the gap is under 15%.
4. **Stage 1: recognition.** `fusion.rs` recognises the applied site, the
   open-row clause shape and `bind (k v) (f => f s′)` in tail position; a
   test lists shapes and verdicts, with §4.2's program and an unapplied
   handler as "not fused". No runtime change. Opus, 60-90 min. Tests: the
   new shape test, `state_handlers_run_as_a_loop_where_they_fit`.
5. **Stage 2: the loop, machine and native.** `FoldStateIn`, the
   resumption that holds the state, both kinds of handler record, through
   `effect.rs`'s shared leaves. Opus, 90 min. Tests: new `-- run:` lines
   in `effect-state.sw` for every case of §4.3 (a multi-shot handler
   outside, `Fail` outside, a stored `k`, a nested same-ability handler,
   the return clause that performs), both
   `run_lines_agree_with_the_reference_evaluator`, the native agreement
   tests for effects, and the generator of `effect_differential` given
   open-row state handlers. Measure on `bench/native/effects.sw`.
6. **Stage 3: `jumpLater`**, for clauses that perform before resuming.
   Opus, 45-60 min. Only with a program that has such a clause in a hot
   loop.
7. **Stage 4: JS**, if D3919 says so. Sonnet, 60 min. Tests:
   `crates/cli/tests/effect_runtime.rs` counts, `extract`.

## 8. Calls I made

- The loop is entered only at an applied site, never by making the fold
  itself cleverer: the alternative (a fold result that acts as the tree
  to every consumer but `bind`-and-apply) needs a new kind of computation
  node and touches every consumer.
- The real `k` is today's unfused resumption, at the cost of keeping two
  handler records, so that everything outside the two recognised shapes
  is covered by §9.2 with no new argument.
- `jumpLater` is its own later stage, not part of the first build.
- Handlers written to return their state function unapplied at an open
  row stay unfused. std has none.

## 9. What I didn't cover

- Nothing was run. The per-operation counts in §2 and §5 are read from
  the code; the instruction figures are native-only.md's from November.
- The exact core term of the applied site, and how a handler with a
  divergence index reaches the runtime's fold at a row with abilities
  (through the library's `foldCompD`): inferred, and stage 0's job.
- Handlers around partial code (`foldD`), where the roguelike's loop
  runs. No fast path of any kind exists there; that would be its own
  note.
- §9.11 C (no `translate` for a call that only widens its row, 16% on the
  same benchmark) is independent of this and still open.
