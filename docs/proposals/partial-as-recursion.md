# `{Partial}` recursion as ordinary recursion (SW-7244)

18 December 2026, Opus, a paper lane with small probes. From the compiled
speed rethink (`native-performance-rethink.md` §3.3, §5.3) and Matt's
D4109 (18 Dec): "yes, a `{Partial}` loop may compile as ordinary
recursion, even if the exact step at which a runaway program is stopped
changes. Results of programs that finish must not change."

Every number is **[measured]** (Speedwell, the release binary of `main` at
`f99fa38f16`, machine load 30 to 40, so instruction counts are solid and
times rough) or **[estimated]**. The probes are in
`docs/reviews/SW-7244-probes/` and `docs/reviews/SW-7238-probes/`.

## 0. The short version

- **The problem.** A recursive call of a `{Partial}` function costs about
  7,500 instructions natively, against about 190 for the same call
  written on fuel: Collatz step counting is **40 times** slower as
  `{Partial}` than on fuel, and the rethink's expression parser 4.1 times.
  Partial code is what newcomers write first.
- **The change.** In the lowering, shared by the machine and native code,
  a partial function whose only ability is `Partial` gets a second,
  ordinary copy: each recursive call is a plain call preceded by a *tick*,
  a few instructions that count it, reset the step budget and check the
  tick limit, exactly as the runner does today when it answers a
  recursion request. Partial code that also uses other abilities keeps
  today's path for now.
- **What it should do.** Collatz near the fuel version: from 270 G
  instructions to about 7 to 13 G **[estimated]**; the expression probe
  from 28.2 G to about 7 to 9.5 G **[estimated]**. Tick counts stay
  exactly the same, so the tick limit (tests, `simulate`) stops a runaway
  program at the same tick as today, and every finishing program prints
  the same. What moves is the evaluation-step budget within one stretch
  (D4109 allows it) and, at the margins, the recursion depth limit (Q1).
- **No real program has a hot partial loop today** (§1.1), so this is for
  what users will write, not for the benchmarks.

## 1. The problem, measured

### 1.1 Real programs that use `Partial`

`grep -rln Partial games/rogue std tools apps aoc bench --include='*.sw'`
finds two files, both the roguelike: `Rogue.play` is a partial loop of one
call per key pressed, each doing a whole turn and a redraw through
`Terminal`. Its partial overhead is a few thousand instructions a key, too
little to see. No AoC day, benchmark, tool or std file has a partial loop.

So, as the brief allows, the stand-in is the next most real program: the
language's own `examples/accept/collatz.sw`, the canonical "nobody knows
it terminates" example, with `collatzSteps` unchanged, summed over 1 to
300,000 by a partial loop (`CollatzPartial.sw`), against the same code on
fuel (`CollatzFuel.sw`). It wasn't written to be fast or slow, and it is
the shape a newcomer writes: non-tail recursion, a little arithmetic per
call.

### 1.2 Measurements

`/usr/bin/time -l stitchwort run --native`, instructions retired, with
each program's start-up (the same file at N = 1: 0.41 G and 0.35 G) taken
off **[measured]**:

| Program | `{Partial}` | fuel | ratio |
|---|---:|---:|---:|
| Collatz, N = 300,000 (35.7 M partial calls), native | 270.0 G, 19.1 s user | 6.76 G, 0.39 s | **40×** |
| Collatz, N = 20,000 (1.8 M calls), machine, start-up not taken off | 19.4 G, 1.38 s | 5.0 G, 0.30 s | 3.9× |
| Expressions (SW-7238 probes, input × 90), native | 28.2 G, 1.88 s | 6.8 G, 0.44 s | 4.1× |

Per partial call, natively: about 7,560 instructions as `{Partial}`, about
190 on fuel (the fuel version also pays for its fuel). On the machine the
partial call costs about 10,400 and the fuel call about 2,500, so the
machine pays the same absolute overhead but hides it behind its own
slower calls. Natively it is everything: the native code returns a
request as data to the runner, the runner crosses back into native code
for each step (§2.2), and each call allocates a request, a computation
node and a continuation closure.

The expression probe loses less (4.1×) because it does more per partial
call. Programs between the two will land between them.

## 2. Today's mechanism

### 2.1 Elaboration (`crates/elab/src/partial.rs`)

A group of partial definitions (one, or several calling each other)
doesn't recurse in the core. For a group `f`, `g`, … the elaborator
submits ordinary declarations: `f.Request` (one constructor per member,
holding its changing arguments), `g.recur xs = lift (Call (L (Recur
(g.request xs))) done)`, `g.description xs` (the member's equations with
every member name standing for its `.recur`; `match`es lifted to helpers
as usual), `f.body r` (by cases on the request, the description), and
`g xs = pfix f.body (g.request xs)`. The kernel's `Delay` and its seven
constants (`crates/core/src/partial.rs`) are opaque: no computation rule,
so nothing a partial program computes reaches the checker.

The lowered IR shows it directly (`STITCHWORT_DUMP_IR=collatzSteps.description`):

```text
fn Main.collatzSteps.description(v0) =
  switch v0 {
    1 => %Effect.now(0)
    _ => %Effect.bindD({ let v1 = <next v0>
                         %Effect.lift(Call(L(Recur(collatzSteps.request(v1))), done-k)) },
                       λ0(v0) => %Effect.now(%Nat.add(1, v0)))
  }
```

Calls from one partial group to another are `%Effect.mapSig(sigFromNo,
%Effect.pfix(G.body, G.request(…)))`.

### 2.2 Running (`crates/rt/src/run.rs`)

`main ()` is a `Delay`, a data structure that the runner steps with an
explicit stack of frames on the heap (the stack-safe machine of
`partial.md` §7.4). The machine or native code computes each function
application the stepping needs; a native run crosses from the runner into
native code and back for each one.

- `pfix f x` enters `f x` and pushes a `Tie` frame. No tick.
- A recursion request `Call (L (Recur r)) k` leaves the focus as an
  operation and is routed to the nearest `Tie`. That is **one tick**: the
  runner counts it, checks the tick limit, starts a new *stretch* (resets
  its own step count and the machine's or native code's,
  `reset_steps`), moves the frames above the `Tie` into an `Await` frame
  unless the call is a tail call, and enters `f r`.
- **Steps** (`Limits::steps`, 10 billion by default,
  `STITCHWORT_WORK_LIMIT`) bound the work of one stretch: frames entered
  between two ticks or operations. Exceeding it is `E-RESOURCE`, "it took
  more evaluation steps than allowed". In a partial program it can only
  fire inside one long total stretch.
- **Ticks** are bounded only when a `Policy::max_ticks` is given: tests of
  partial programs and `Session::simulate` (1,000,000, "`main` made more
  than 1,000,000 recursive calls"). A run that needs one tick more than
  its limit is *inconclusive* (`Outcome::OutOfTicks`), never a failure.
  `stitchwort run` sets no tick limit: a runaway tail-recursive partial
  loop runs until it is killed, today and after this change.
- **Depth**: the runner's frames are limited by `Limits::frames`: 2
  million on the machine, the native frame limit (16 million, or fewer
  for wide frames, `native_frame_limit`) on a native run. A non-tail
  partial recursion adds about one runner frame per pending call (the
  `Await`; the frames it holds aren't counted).
- The playground runs the machine in a web worker, which the page
  terminates to stop a run that takes too long; `LiveRun` returns to the
  page whenever the program waits for a key.

### 2.3 The other runners

- **The reference evaluator** (`run --reference`, `crates/driver/src/run.rs`
  over `stitchwort_core::step`) is the specification of ticks. The
  partial model (`crates/partial-model`) checks it.
- **JavaScript** (`run --js`, `crates/js`) generates its own code for
  `pfix` and has no tick counter.

### 2.4 A runaway non-tail recursion today

`Runaway.sw` (`def down (n: Nat): {Partial} Nat := 1 + down (n + 1)`),
`run --native` **[measured]**: after 10 s and 4.6 GB resident, `E-RESOURCE`
"ran out of resources: it recursed more deeply than allowed", with the
note "the recursion was deepest in the effect runtime's frames: 3
effectful calls waiting for a result (…), 15999996 recursive calls
waiting for a result, 1 recursive functions, 1 ability translations";
exit status 2.

## 3. The design

### 3.1 Which code qualifies

A definition qualifies if its result is `Delay ops res a` with `ops`
either `NoOp` (a whole partial function seen from outside, row
`{Partial}`) or `Plus (Rec R) NoOp` (a description or match helper inside
a group, whose only operations are its group's recursion requests). That
is: **`Partial` is its only ability.** It's read off the type in
`erasure::def_shape`, which already computes `partial`; it gains a
`pure_partial` flag. Lambdas lifted out of such a definition inherit it.

This covers self-recursion and mutual recursion (one group, any number of
members), and calls from one qualifying group to another. It excludes:

- **Partial code that also uses other abilities** (`{Fail, Partial}`,
  `{IO, Partial}`, a row variable `{Partial | e}`). Its operations must
  still reach a handler or the host as data, so the gain would come from
  §5.1 of the rethink (effectful code compiled to plain code when its
  handler is in view), not from here. Stage 3 revisits it, measured
  first. Such code can still *call* qualifying code and gets the gain
  there: the expression probe's `lineValue` is `{Fail, Partial}`, and the
  parser it calls is `{Partial}`.
- **A partial call through an unknown function value** (a parameter `f:
  A → {Partial} B` applied, where specialisation didn't make it known).
  In stage 1 a definition whose body has one keeps today's path whole;
  stage 2 runs just that call on a nested runner instead.

### 3.2 The translation

After `optimize` (so inlining, specialisation and lambda lifting have
happened on the `Delay` form, which is pure and total) and before `sums`,
`trmc`, `dead_params` and `reuse` (`lower.rs`, `lower_main`), a new pass
`direct.rs` gives every qualifying definition `d` a *direct twin* `d!`
whose result is the plain value. The twin's body is `T(body)`, where `T`
maps an IR expression of `Delay` type to one computing its value:

| `Delay` expression | `T` of it |
|---|---|
| `%now(e)` | `e` |
| `%bindD(d, λx. body)` | `let x = T(d) in T(body)` |
| `%bindD(d, k)`, `k` a known closure of a qualifying function | `let x = T(d) in k!(captures…, x)` |
| `%lift(Call(L(Recur(G.request_k(as…))), done-k))` | `let _ = %tick() in G.description_k!(as…)` (the request's constructor names the member) |
| `%lift(Done(v))` | `v` |
| `%pfix(G.body, r)` | `G.body!(r)`, **no tick** (entering a `pfix` isn't one) |
| `%mapSig(m, d)` with `d` qualifying at `NoOp` | `T(d)` (nothing can cross it) |
| a call `f(as…)` of a qualifying definition | `f!(as…)` |
| `let`, `match`, `switch`, `if` | the same, with `T` in the body or arms |
| anything else | not translatable: stage 1 leaves `d` on today's path; stage 2 calls `%runPure(e)` |

Every result of `T` that may tick (a tick, a call of a twin) is bound by a
`let` or is in tail position, never an argument or a field. `validate`
checks this, so a later pass that drops unused arguments
(`dead_params`) can never drop a tick or a call that may not finish. The
passes after `direct` are audited for anything that drops, duplicates or
moves a `let`: `sums`, `trmc` (which keeps evaluation order) and `reuse`
are expected to be fine, and the lane says so in the ticket.

Running before `optimize` would give the twins more simplification, but
`optimize` assumes everything is total (it drops a binding nothing reads,
and moves work between branches); keeping the twins out of its sight
removes that whole class of bug. Stage 1's result decides whether it is
worth teaching `optimize` what may not finish.

For Collatz the twin is the fuel version without its fuel:

```text
fn Main.collatzSteps.description!(v0) =
  switch v0 {
    1 => 0
    _ => let v1 = <next v0>
         let _ = %tick()
         let v2 = Main.collatzSteps.description!(v1)
         %Nat.add(1, v2)
  }
```

The original definitions stay: other code may still build the `Delay`.
Where code on today's path builds `%pfix(G.body, r)` for a qualifying `G`
(the call from `main`, or from `{Fail, Partial}` code), it builds
`%runDirect(G.body!, r)` instead: a new runtime `Delay` node (not a kernel
constant: the kernel and `docs/core.md` are unchanged) that the runner
steps, like `Pfix`, only when it reaches it, by calling `G.body!(r)` and
continuing with its value. So a `Delay` built and never run still runs
nothing, and the entry is one runner step, with no tick, as today.

### 3.3 Ticks and steps

`%tick()` is a new primitive in the shared IR, implemented by the machine
and by native code. It does what the runner does today on a recursion
request, in the same order:

1. If a tick limit is set and the ticks so far have reached it, stop:
   the run ends as `Outcome::OutOfTicks` (inconclusive), as today. On
   native code this is a new exit code beside `OUT_OF_STEPS` and
   `OUT_OF_FRAMES`; on the machine a stop the runner turns into the
   outcome, never into an error message.
2. Count the tick, in the **runner's** tick count (native code reads and
   writes it in the `Context`, which gains `ticks` and `max_ticks`), so
   ticks answered by the runner and ticks taken in direct code add up to
   one number.
3. Start a new stretch: the step count goes back to zero (natively, the
   pinned "steps left" register is set to the limit).

So the check sits **per partial call**, where the request was, not per
loop back-edge: a partial call is the only place a partial program can
fail to make progress, and putting it there keeps the tick count exactly
the reference evaluator's. Natively it is about seven instructions **[estimated]**.

Steps are still counted per frame entered, by the existing counter. The
difference from today: the runner's own transitions (entering a `Tie`,
routing a request, building an `Await`) no longer count, so a single long
stretch hits the 10-billion step budget a little later. D4109 covers
this.

### 3.4 What the user sees

| Situation | Today | After |
|---|---|---|
| A program that finishes | its output | the same output, the same tick count |
| Tick limit (tests, `simulate`) | inconclusive at tick *n* + 1 | the same, at the same tick |
| One stretch over the step budget | `E-RESOURCE` "more evaluation steps than allowed", exit 2 | the same message and exit code; the step at which it fires may move (D4109) |
| Runaway tail-recursive loop under `run` | runs until killed | the same |
| Runaway non-tail recursion | `E-RESOURCE` "recursed more deeply than allowed", exit 2, at `Limits::frames` pending calls | the same message and exit code, at `Limits::frames` frames of the twin (§3.5); the note names the function |
| Playground runaway | the page ends the worker | the same |

The depth note changes from "the effect runtime's frames: … 15999996
recursive calls waiting for a result …" to the machine's and native
code's ordinary report, which names the deepest functions. The twins
carry their member's name (`collatzSteps`, not
`collatzSteps.description!`), so the note names the user's function. The
headline, code and exit status are unchanged. (The orchestrator's call:
it is wording, and better wording.)

### 3.5 Stack depth

A non-tail partial call now holds a real frame, on the machine's frame
stack or the native stack, instead of a runner frame on the heap. Both
are limited to the same number as today's runner frames (`Limits::frames`:
2 million on the machine, the native frame limit natively), and the
native stack guard (`OUT_OF_FRAMES`, checked on entry) applies unchanged,
since the twins are ordinary functions.

- **Frames per pending call.** Today about one runner frame per pending
  partial call. After, one twin frame per pending call when the recursive
  call sits in the description itself (Collatz, the expression probe),
  and two when it sits in a lifted `match` helper that the description
  calls other than in tail position. So the depth at which a runaway
  stops is the same or up to about half **[estimated]**.
- **Memory.** Today's runaway reached 16 million levels with 4.6 GB
  resident (§2.4). A native frame is a few hundred bytes of stack; 16
  million touch about 6 GB (`budget.rs`'s note on `native_frames`)
  **[estimated]**, about the same.
- **A finishing program very deep in non-tail partial recursion** (over
  half the limit: a million pending calls on the machine, eight million
  natively) could now run out of depth where today it finishes, when its
  recursion runs through a helper. That is Q1.
- Tail calls stay flat: a tail partial call becomes a tail call
  (`return_call` natively), as the runner today drops a tail call's
  frames.

### 3.6 The machine, native code and the reference

The pass is in the shared lowering, so the machine and native code run
the same twins and tick at the same calls. The reference evaluator
stays as it is and stays the specification: tick counts are preserved
exactly, so the existing comparisons of ticks between the reference and
the fast runtime (`tick_counts.rs`) are the main guard, unchanged. The JS
backend is untouched.

## 4. Stages

Each stage states its prediction first and stops under half of it (the
rethink's §4).

**Stage 0: the ceiling. Done here.** The fuel twins are the ceiling:
Collatz 270.0 G → 6.76 G, expressions 28.2 G → 6.8 G. Lowering a tick per
call adds about 0.25 G to Collatz's ceiling **[estimated]**.

**Stage 1: qualifying groups compile to direct twins** (Opus, one lane;
about 2 hours **[estimated]**). `def_shape`'s `pure_partial`; the `direct`
pass with stage 1's fallback (keep the definition on today's path); the
`%tick` primitive and `%runDirect` node on the machine and natively; the
twins' display names; `validate`'s rule; tests (§5).

- *Prediction*: Collatz native 270 G → **13.5 G or less** (20×, half the
  ceiling's gain lost to anything we didn't foresee); expressions-partial
  native 28.2 G → **9.5 G or less**; Collatz on the machine at least 2.5×.
- *Stop*: Collatz above 141 G or expressions above 18.9 G (under half the
  predicted saving): write up why, and don't polish.

**Stage 2: partial calls through function values, and no
all-or-nothing** (Sonnet, from stage 1's code; about an hour
**[estimated]**). A `Delay` expression `T` can't translate, in a
qualifying definition, becomes `%runPure(e)`: the runtime steps that one
`Delay` on a nested run of the runner, sharing the tick count and step
budget, and returns its value. It can only meet recursion requests tied
inside it, since the row has no other operations. So a definition is
never left on today's path because of one call.
*Build only if* a program with a hot partial call through a function
value turns up (none does today; `examples/accept/partial-map-self.sw`
and `partial-filter-lambda.sw` are the shapes); its twin first, as in
stage 0.

**Stage 3: partial code with other abilities** (conditional). Only after
the rethink's §5.1 design says how effectful code compiles when its
handler is in view; translating to the effect runtime's computations
instead of `Delay`s would remove the routing and the runner crossing but
keep a closure per call. First write the twin of one `{Fail, Partial}`
loop by hand and measure it.

## 5. Tests

Run on the stage 1 lane, one at a time:

- **Pins that must pass unchanged**: `crates/rt/tests/it/tick_counts.rs`
  (the reference and the fast runtime need the same ticks, end the same
  way and print the same at every limit; Collatz 27 needs 111 ticks,
  non-tail and mutual recursion, a partial `main` that fails deep in
  recursion, a partial map adding no ticks of its own);
  `crates/driver/tests/proofs/partial.rs` (ticks against the model);
  `crates/rt/tests/it/partial_handlers.rs` and the partial tests of
  `effect_runtime.rs` (mixed rows: the path stage 1 leaves alone);
  `live_run.rs`; the `examples/accept/partial*.sw`, `collatz.sw`,
  `adder.sw` and `cat.sw` example kinds. No existing test pins the depth
  note's wording.
- **New**:
  - `tick_counts.rs` gains a native leg for the qualifying programs
    (today it compares the reference with the machine only), and the
    expression probe's mutual recursion.
  - A runaway non-tail qualifying recursion on the machine and natively
    (`STITCHWORT_NATIVE_FRAMES` set low, as the existing depth tests do):
    `E-RESOURCE`, "recursed more deeply than allowed", exit 2, the note
    naming the function.
  - A runaway tail-recursive qualifying loop under a tick limit:
    inconclusive at exactly the limit, natively and on the machine.
  - A partial call whose result nothing reads (`let _ := spin ()`)
    still runs: inconclusive under a tick limit, not finished.
  - A qualifying `Delay` built and never run runs nothing.
  - A finishing non-tail qualifying recursion a million levels deep, on
    both, within the default limits.
  - The two probe pairs' outputs agree (`CollatzPartial.sw` against
    `CollatzFuel.sw`; the SW-7238 pair), and their instruction counts go
    in the performance log with the prediction above.

## 6. Risks

- **Totality assumptions in later passes.** The IR passes assume pure,
  total code (`opt.rs`: "a binding nothing reads is dropped"). Running
  `direct` after `optimize`, binding every tick and twin call with a
  `let` or leaving it in tail position, and checking that in `validate`
  contains it; the passes after it are audited (§3.2).
- **A constant partial definition** (no runtime parameters) would make a
  twin with none, which a backend may treat as a constant and evaluate
  at start-up. Twins always take at least a unit parameter.
- **Depth at the margin** (Q1).
- **Agreement drifts.** The twins exist on the machine and natively but
  not in the reference or JS. The guard is that tick counts are exactly
  the reference's, which `tick_counts.rs` checks at every limit.
- **The gain lands where nobody is.** No benchmark or AoC day uses
  `Partial` in a hot loop (§1.1), so the core ten won't move. The case
  for it is that partial loops become as fast as fuel, so nobody need
  learn to write fuel for speed.

## 7. Questions for Matt

**Q1.** A program that finishes today with very deep non-tail partial
recursion (over about a million pending calls on the machine, eight
million natively, and only when the recursive call sits inside a
`match` helper) could now stop with "recursed more deeply than allowed",
as the same recursion written without `Partial` already does at that
depth. Keeping such programs exactly as today would mean keeping deep
non-tail partial calls on the heap, which keeps most of the cost.
Accept this edge of the depth limit? [rec: yes]

## 8. Sources

- `crates/elab/src/partial.rs` (the group translation), `crates/core/src/partial.rs`
  (the kernel's `Delay`), `crates/rt/src/run.rs` (the runner: ticks,
  stretches, `Tie`, `Await`, routing), `crates/rt/src/shared.rs` and
  `crates/core/src/budget.rs` (limits), `crates/rt/src/erasure.rs`
  (`def_shape`), `crates/rt/src/lower.rs` (the pass order), `crates/native/src/n1.rs`
  (the pinned step register), `crates/web/src/live.rs` and
  `web/playground-worker.js` (the playground).
- `docs/proposals/partial.md` §7.4 (stepping, ticks and policies),
  `native-performance-rethink.md` §3.3, §4, §5.3.
- Probes: `docs/reviews/SW-7244-probes/` (Collatz pair, runaway) and
  `docs/reviews/SW-7238-probes/` (expression pair).
