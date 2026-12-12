# Speed push, stage 2: which compilation changes next?

SW-6710, 12 December 2026, Fable, a paper lane. Nothing was built, run or
measured for this note: every number is quoted from a report in the
repository, or is an estimate and says so. It follows
[native-strategy-survey.md](../proposals/native-strategy-survey.md) (D4057 to
D4060), the stage 0 baseline
([SW-6653](../reviews/SW-6653-stage0-baseline.md)) and stages 1a and 1b
([SW-2135](../reviews/SW-2135-stage1a.md), SW-6662), and doesn't repeat the
survey's comparison of languages.

Claims are marked:
- **[measured]**: a number from one of our reports, cited.
- **[read]**: seen in this branch's code (`lane/SW-6710`, from `main` at
  `775eb63b6`), with the place.
- **[source]**: an outside paper or source file fetched for this note on
  12 December by a research agent, which searched its text; quoted words
  are from that text (§5).
- **[survey]**: an outside claim taken from the survey or an earlier note of
  ours, which fetched it then; not re-read today.
- **[estimated]**: my reasoning, shown. Treat every estimate as an upper
  half of the truth: our last three predictions of this kind came in at a
  third to a half of what was predicted (operations in place stage C, the
  proof tools, compact values).
- **[unverified]**: could not be confirmed.

## 0. Summary

**The question.** Stage 1 (specialisation) took the core ten down about 19%
in instructions (16.3% then 3.6%) **[measured]**. What should stage 2 be?

**Where the time is now.** Two programs, expressions and scan, are 59% of
the core ten's time and didn't move in stage 1 (±0.2%). On them the program's
own code is a fifth of the time; the effect runtime, freeing, allocating and
generic applies are the rest. On the other programs that allocate, freeing
is still 10 to 25% of the time and comes through one generic routine in the
Rust runtime **[measured]**.

**The ranking** (gains are of native instructions on the core ten's
geometric mean, all **[estimated]**; costs are agent time judged from the
actual times of similar closed tickets):

| # | Change | Helps | Predicted gain | Cost | Needs Matt? |
|---|---|---|---|---|---|
| 1 | **Cheaper freeing**: the runtime's free routine without a work list allocated per free, freed cells kept for reuse, then closures as one allocation | 8 of 10 programs | 3.5 to 6% (6 to 10% on disk, bridge and the parsers) | 2 to 3 lanes, 1.5 to 3 hours in all | no |
| 2 | **Effect operations that answer at once run where they are performed, and a bind's closure is built only when something really pauses** (Koka's design; our "operations in place" stages C to E) | expressions, scan, bridge; a little on disk and matcher | 6 to 14% on the geomean; 1.3 to 1.8× on the two parsers; 15 to 29% of the core ten's total time | 4 to 5 lanes and a Fable review, 5 to 7 hours | **yes** (D3430 stopped it; D4059 said decide after stage 1) |
| 3 | **Reading a global without a runtime call** | octopus (8% of its time is `sw_global`); others unknown | 0.5 to 1.5% (6 to 9% on octopus) | 1 lane, about 30 minutes | no |
| 4 | **The per-call checks in generated code** (SW-2322, re-scoped) | binary-trees, memory-game, and the 62 to 65% of octopus, matcher and dijkstra that is generated code | 1 to 4%, a guess until the first measurement | 30 minutes to measure; 1 to 2 lanes to build | no |
| 5 | **Specialisation stage 1c** (SW-6685) | dijkstra | under 1% (5 to 10% on dijkstra) | 1 lane, about 35 minutes | no |
| 6 | **Results returned without a cell** (a pair or an `Option` built by a callee and taken apart by its caller) | unknown: needs a count first | not predicted | 30 to 45 minutes to count; 4 or more lanes to build | later |

Not ranked, because already measured or decided: one-word values (1.09×
then 1.08× by our model, SW-2441, on hold by D3435; the survey says to rerun
the model after stage 2), a C or LLVM backend (D4057), fibres as in OCaml 5
(§5.3: wrong fit for resumptions used more than once), and compiling known
handlers away (D3446).

**Do first.** One short measurement lane (§4), then **change 1, cheaper
freeing**. It is the only candidate whose target is a measured hotspot on
most programs, that needs no decision, that changes no step count, result or
allocation trace, and whose first stage is under an hour. Change 2 is larger
on paper and is the only thing that moves the two slowest programs, but it
is Matt's to reopen, it has run three times over its prediction before, and
its cheap check (rerunning SW-2493's two scratch loops on today's `main`)
fits in the same measurement lane, so the decision can be taken with a fresh
number.

**For Matt** (§6): whether to reopen operations in place as stage 2's effect
work, now that stage 1's numbers are in.

## 1. Where the time goes now

### 1.1 By program

All **[measured]**: times from `task bench:compare` on Overmind at
`29d2f6244` (stage 0); instructions from `task bench:instructions`, stage 0
at `39a701661` and after stage 1a at `23628d4c9`
([SW-6653](../reviews/SW-6653-stage0-baseline.md) §1, §2, §5). The last
column applies stage 1b's measured changes (performance log, SW-6662:
dijkstra −21.8%, disk −5.4%, octopus −4.8%, bridge −1.6%, memory-game −0.4%)
to the stage 1a counts; it is **[estimated]** arithmetic, since no run has
counted all ten after 1b.

| Program | native s (stage 0) | × CPython | × Lean | instructions, stage 0 | after 1a | after 1b (est.) |
|---|---:|---:|---:|---:|---:|---:|
| pidigits | 1.23 | 0.33 | 0.62 | 9.44 G | 9.44 G | 9.4 G |
| binary-trees | 2.34 | 0.24 | 2.4 | 21.27 G | 21.26 G | 21.3 G |
| memory-game | 2.26 | 0.28 | 2.9 | 15.41 G | 14.10 G | 14.0 G |
| dijkstra | 2.35 | 2.8 | 11.2 | 16.38 G | 15.61 G | 12.2 G |
| octopus | 2.64 | 1.7 | 11.7 | 23.43 G | 11.38 G | 10.8 G |
| disk | 6.67 | 3.0 | 8.8 | 49.65 G | 49.45 G | 46.8 G |
| expressions | 23.08 | 10.7 | 34.9 | 159.02 G | 159.05 G | 159.1 G |
| scan | 24.13 | 28.5 | 41.1 | 170.45 G | 170.77 G | 170.8 G |
| matcher | 7.25 | 1.6 | 8.5 | 61.23 G | 27.69 G | 27.7 G |
| bridge | 8.36 | 2.4 | 10.1 | 62.26 G | 54.75 G | 53.9 G |
| **all ten** | **80.3** | 1.80 (geomean) | 7.57 (geomean) | 588.5 G | 533.5 G | 526 G |

(The ratios are the stage 0 times divided out; they are from before stage 1.
No time comparison has been run since.)

- **Expressions and scan are 59% of the time** (47.2 of 80.3 s) and, after
  stage 1, 63% of the instructions (330 of 526 G). Stage 1 moved them by
  +0.02% and +0.19%.
- In the geometric mean each program counts one tenth, so the two parsers
  are 20% of the measure the stage gates use, however slow they are. A
  change that makes them 1.5× faster moves the geomean by 8%; the same change
  removes 20% of the total time. Both figures are given below.

### 1.2 By bucket

Shares of user time, `perf record` at 1999 Hz, self time only, stage 0
(SW-6653 §3) **[measured]**; for octopus, matcher and dijkstra the second
figure is after stage 1a (SW-6653 §5). The buckets are that report's, by
symbol name; it warns they agree only roughly with the November samply
profiles.

| Program | generated code | allocating | freeing | apply and closures | effect runtime | other runtime |
|---|---:|---:|---:|---:|---:|---:|
| pidigits | 0.3% | 1.5% | 0.8% | 0.0% | 0.1% | 97.3% (big numbers) |
| binary-trees | 98.4% | 0.5% | 1.0% | 0.0% | 0.0% | 0.1% |
| memory-game | 86.1% | 0.0% | 3.9% | 0.0% | 0.0% | 9.9% |
| dijkstra | 58.1 → 62.6% | 7.0 → 6.2% | 16.9 → 15.3% | 12.7 → 11.1% | 0.2% | 5.0 → 4.6% |
| octopus | 60.2 → 65.1% | 8.7 → 6.0% | 17.5 → 9.8% | 8.5 → 8.2% | 0.0% | 5.1 → 10.9% |
| disk | 48.6% | 11.2% | 24.8% | 4.1% | 7.2% | 4.1% |
| expressions | 21.0% | 11.3% | 25.0% | 10.7% | 22.8% | 9.3% |
| scan | 18.9% | 10.1% | 27.3% | 11.2% | 22.8% | 9.7% |
| matcher | 58.5 → 64.5% | 9.2 → 9.3% | 16.3 → 15.4% | 10.0 → 2.7% | 2.4 → 6.0% | 3.7 → 2.1% |
| bridge | 36.0% | 11.0% | 23.0% | 8.7% | 14.0% | 7.3% |

Weighted by each program's stage 0 time **[estimated]** from the two tables,
the core ten's 80 s is roughly: generated code 34%, freeing 22%, effect
runtime 16%, allocating 10%, apply and closures 9%, other runtime 9%.
Freeing is the largest bucket after the programs' own code, and the only
runtime bucket that is large on eight programs.

### 1.3 What the buckets are made of

- **Freeing.** Generated code decrements a count inline; when it reaches
  zero it calls `sw_drop_words`, which is Rust's `drop` of the value
  (`crates/native/src/n1.rs`, `drop_value_untagged`;
  `crates/rt/src/native_abi.rs`, `sw_drop_words`) **[read]**. That drop
  (`crates/rt/src/value.rs`, "freeing") never recurses: for a cell, closure
  or partial application with any child that is itself a cell, closure or
  array, it makes a new `Vec`, moves the children into it, and loops,
  popping a value, asking `Rc::get_mut` whether it is the last reference,
  moving *its* children onto the list, and letting Rust free it **[read]**.
  So each such free costs one allocation and one free of the work list on
  top of the frees it is there to do, and every cell goes back to mimalloc
  one at a time. Only a cell that a `match` takes apart while unique is
  freed inline and kept on the run's cell cache for the next allocation
  (`crates/rt/src/cell_cache.rs`: "a cached block is ... one that native
  code's `Unpack` emptied") **[read]**. In November the "drop walk" (these
  functions) was 18 to 33% of all *instructions* on seven programs: matcher
  18.5%, dijkstra 20.4%, octopus 25.1%, memory-game 25.2%, expressions
  32.8%, scan 33.0% ([SW-2427](../reviews/SW-2427-value-width-instructions.md))
  **[measured, 8 Nov; cells freed inline since then have left it]**.
- **The effect runtime, and most of the parsers' closures.** Effectful code
  is compiled as `bind c k`: the continuation `k` is a closure, built before
  `c` runs (`sw_bind`, `native_abi.rs`: "`c` is taken; `k` only if it
  returns 0") **[read]**. A closure is two allocations, the `Rc<Fun>` and a
  box of captures (`value.rs`, `Fun::Closure`) **[read]**. An operation is a
  `Call` node handed back to the handler's loop, which finds the clause,
  runs it, and applies the pending continuations
  (`crates/rt/src/effect.rs`, module comment) **[read]**. On 9 November one
  `Parse` operation cost 12.5 K to 17.5 K instructions, of which the floor
  for *any* operation of *any* ability (`Tick`, a handler that does nothing)
  was 5,680: about 10 allocations and frees, 6 generic applies, 3 loop
  steps ([SW-2493](../reviews/SW-2493-parse-operation-cost.md))
  **[measured]**. Compiled handler dispatch and the R stages have since
  taken expressions from 237.7 G to 159 G; with about 13.6 M operations
  (237.7 G / 17.5 K) that is about 11.7 K an operation today
  **[estimated from measured counts]**. Lean does the whole program in
  about 6 G **[measured, SW-2493]**.
- **Generic applies that remain** are the effect runtime's own on the
  effect-heavy programs: 65 to 86% of them pop a continuation, call a clause
  or step a state handler
  ([SW-6654](../reviews/SW-6654-stage0-specialisable.md)) **[measured]**.
  Specialisation can't reach them (D4059's question).
- **Reading a global.** `Global g` is always a call to `sw_global` and a
  clone of what it finds, for a function value as for a constant already
  computed (`n1.rs`, `Gen::global`) **[read]**. After stage 1a, `sw_global`
  is 8.0% of octopus and `Value::clone` 4.7% (SW-6653 §5) **[measured]**.
  Which global the hot loop reads is not known.
- **Generated code** on binary-trees is two functions; on octopus after 1a
  it is 28% in one copy of `Std.Nat.sumFrom` with its lambdas pasted in,
  which is simply the program's inner loop now. In November, stack traffic
  was 12 to 15% of all instructions in generated code and callee-saved saves
  2 to 9% (SW-2427) **[measured]**. Lean's C for these ports loses only
  1.07× from `-O3` to `-O1` (SW-6654) **[measured]**, so it is the shape of
  the code (three-word values, the per-call checks), not instruction
  selection, that is left.

## 2. The candidates, ranked

### 2.1 Cheaper freeing

**Mechanism.** Three steps, each measured alone.

1. *The free routine without an allocation.* Replace the per-free `Vec`
   with either a work list kept for the run (its capacity survives between
   frees) or ordinary recursion to a fixed depth and the work list only past
   it. The checker's evaluator made the second choice for the same reason
   (SW-2482: always-iterative freeing cost 1.3 to 1.6% of `check`; recursion
   to 128 levels then iterative cost 0.2 to 0.6%) **[measured]**. Lean frees
   with a work list threaded through the objects being freed, so it
   allocates nothing either (§5.2) **[source]**.
2. *Freed cells go to the cell cache.* A cell of 1 to 8 fields freed by the
   walk is pushed on the same per-run lists that inline allocation pops
   from, instead of going back to mimalloc. Koka and Lean get the same effect
   from mimalloc's own free lists because their allocation and free are
   inlined C (cell-allocator.md §2) **[survey]**; ours cross Rust's
   allocator shim.
3. *A closure is one allocation* (the captures after the header, as a cell's
   fields are), so its free is one free and it can use the cache. This
   overlaps candidate 2: if operations run in place, most of the parsers'
   closures are never built. Do it after that decision.

What this is *not*: Perceus's "drop specialisation" in generated code. We
already have its main case: a `match` on a unique cell moves the fields out
and frees or reuses the cell inline (`Unpack`). The remaining cost is in the
generic walk for values that die without being matched.

**Targets.** The freeing bucket: disk 24.8%, expressions 25.0%, scan 27.3%,
bridge 23.0%, dijkstra 15.3%, matcher 15.4%, octopus 9.8%; and a part of
allocating (the work list's allocation is in that bucket; step 2 moves cell
allocations from mimalloc to the inline pop).

**Predicted gain [estimated].** If steps 1 and 2 remove a quarter to two
fifths of the freeing bucket (the work list's allocation and free, the
second visit through Rust's drop glue for each cell, and mimalloc's free for
cached sizes), that is 6 to 10% on disk, bridge, expressions and scan, 4 to
6% on dijkstra and matcher, 2.5 to 4% on octopus, about 1% on memory-game,
nothing on binary-trees and pidigits: **3.5 to 6% on the core geomean**. I
have no measurement of how the freeing bucket splits between the walk's own
overhead and the unavoidable part (the count tests and the frees
themselves), so the fraction is a guess; the first measurement below
replaces it. Step 3 is worth about 3 to 7% more on the parsers and bridge if
candidate 2 is not built, and little if it is.

**Cost.** Step 1: one lane, 20 to 40 minutes (compare SW-2462, one-object
resumptions, 16 minutes; SW-2559, the cell cache's exact count, 13 minutes).
Step 2: one lane, 30 to 60 minutes (SW-2363, the cell cache itself, took
76). Step 3: one Opus lane, 60 to 90 minutes, plus a review, since it
changes a layout native code reads (SW-2565, borrowing B1, took 115).

**Risks.**
- The allocation trace: native code and the machine must still make the
  same allocations and frees, event for event. Steps 1 and 2 change how
  memory is freed, not which objects die when, and the cache is already
  switched off while a trace records; the order in which a structure's cells
  are freed may change with recursion, which the trace would see. Keep the
  order the work list gives today, or change both runners together.
- Deep structures: recursion must stay bounded (SW-2452's fuzzer cases).
- Step 2 holds memory in the cache that mimalloc would otherwise reuse for
  other sizes; the cache is capped at 64 MB already.
- The store-buffer stalls SW-2427 found in `value::free` suggest part of
  the cost is copying 24-byte values through memory, which this keeps.

**Measure first** (in the measurement lane, §4). In the `call-counts` build,
count frees by what dies (a cell by arity, a closure, a partial application,
a resumption, an array), how many had a child needing the walk (each of
those is one work-list allocation today), and how many cells each walk
freed. If fewer than a third of frees allocate a work list on disk and
expressions, step 1 is worth under 2% and step 2 should go first.

### 2.2 Operations answered where they are performed, and binds that build no closure

**Mechanism.** This is Koka's compilation of effects (§5.1), which our own
[operations-in-place.md](../proposals/operations-in-place.md) already
designs for Stitchwort with its soundness argument:
- an operation whose handler clause answers and carries on (calls `k` once,
  last: "tail-resumptive") is run as a direct call at the point it is
  performed, on a stack of running handlers kept beside the frames; nothing
  is captured (stages C and D);
- effectful code is then mostly ordinary calls that return a value, and
  `bind c k` builds `k`'s closure only on the path where `c` really paused
  (stage E; Koka's "bind inlining");
- every other clause (one that resumes twice, later, or never) takes today's
  path unchanged, so `Each.fork` and `Parse.stop` keep their meaning.

It is general: any ability, any handler, user-written or std's. It is not
the specialisation for known handlers that D3446 declined, and it doesn't
touch the parser library.

**Targets.** Effect runtime (expressions and scan 22.8%, bridge 14.0%, disk
7.2%, matcher 6.0%), the effect runtime's share of generic applies (about
70% of 11% on the parsers), and the closures, `Bind` nodes and resumptions
among what is allocated and freed.

**Predicted gain [estimated], with its history.**
- operations-in-place.md predicted 2 to 3× on the parsers. Stage C alone, on
  the machine, cut effect-loop steps 3 to 26× and time by 1.04 to 1.11×
  **[measured, SW-2350]**. SW-2417 then bounded stage D at 1.25 to 1.3× and
  D with E at 1.5×, from shares, and Matt stopped the work (D3430).
- SW-2493 measured afterwards that an operation run in place by hand costs
  340 instructions against 5,680 for `Tick`, and 3.4 K against 8.9 K for
  `Parse.next`, and estimated −42 to −62% on expressions **[measured loops,
  estimated totals]**. About a third of that total has since been removed by
  other means (dispatch, the R stages), some of it the same instructions.
- From today's shares: all of the effect runtime (23%), the effect
  runtime's applies (about 7%), and between a third and a half of
  allocating and freeing (12 to 18%) would be the most it could remove on
  the parsers: 42 to 48%, or 1.7 to 1.9×. A removed call isn't free, and the
  last prediction of this kind was three times too high, so I predict **1.3
  to 1.8× on expressions and scan**, 1.1 to 1.25× on bridge, 1.03 to 1.08×
  on disk and matcher. That is **6 to 14% on the core geomean** and **15 to
  29% of the core ten's total time**.
- Stage E matters as much as D: without it the closures stay (SW-2417's
  bound for D alone is 1.3×).

**Cost.** Stage C again on the machine (70 minutes last time; the branch was
deleted, but §12 of the note records it as built), stage D in native code
and stage E (neither ever built; my estimate is 90 to 120 minutes each), a Fable
review of the consumer-link condition before the flag goes on (15 to 20
minutes on past reviews), and a measurement after each. **About 5 to 7
agent-hours over 4 to 5 lanes.**

**Risks.**
- Soundness. A computation is a value in Stitchwort, so an operation can be
  made in one place and handled in another; the handler found when an
  operation is performed must be the one that will fold it. The design's
  "consumer link" falls back to today's path where it can't tell; a missed
  case costs speed, never correctness, *if* the link is right. Koka reports
  the tail-resumptive optimisation "surprisingly subtle to get correct"
  **[survey, tail-resumptive-handlers.md]**.
- Effect and step counts change (fewer); D3412 accepted that for stage B.
- Two runners and the JavaScript backend must agree; the JS backend would
  keep its own lowering.
- The prediction, as above.

**Measure first.** Rerun SW-2493's two scratch loops (`Tick` and `next`,
each as written and emulated in place; §9 of that review has the lines) on
today's `main`: about 20 minutes, in the measurement lane. Today's floor and
the in-place cost, times the operation counts already measured, give the
saving in instructions for expressions and scan before anything is built.
Go only if that says 25% or more on both. Then build C and D behind the flag
and measure before E.

### 2.3 Reading a global without a runtime call

**Mechanism.** Where generated code reads a global's value (a function
value, or a constant already computed), load it from the run's table of
globals inline: test the slot, copy three words, increment the count; call
the runtime only the first time. Alternatively or as well, the optimiser
could bind a constant read inside a specialised loop once outside it.

**Targets.** Octopus: `sw_global` 8.0% and part of `Value::clone` 4.7%
after stage 1a **[measured]**. It was not among octopus's top five before
1a, so the specialised copies probably read a constant on every round that
the generic code received as a capture **[estimated; not looked at]**.

**Predicted gain [estimated].** 6 to 9% on octopus. Unknown elsewhere: the
stage 0 report lists only five symbols a program. **0.5 to 1.5% on the
geomean.**

**Cost.** One lane, about 30 minutes (SW-2329, inline fast paths for
comparisons, took 15; SW-2321, inline cell allocation, 18).

**Risks.** Small. The first read of a constant still counts a step and a
frame as now; the inline path is only for a slot already filled.

**Measure first.** `perf report` on Overmind's existing stage 1a profiles
for `sw_global`'s share on all ten, and `STITCHWORT_NATIVE_DUMP` on
`Std.Nat.sumFrom`'s hot copy to see which global it reads. If it is one
constant read per round, hoisting it in `opt.rs` may be the better fix.

### 2.4 The per-call checks in generated code

**Mechanism.** Every call counts a step, checks the frame limit, and tests
an error flag in memory after it returns (`n1.rs`, "Counting") **[read]**.
The step count and frames pending are already in registers; what SW-2322
still proposes is the error flag (return it in a register, or unwind by
another route) and fewer stack checks. The limits stay exact (D1253).

**Targets.** Generated code where calls dominate: binary-trees (98%),
memory-game (86%), and the 62 to 65% of octopus, matcher and dijkstra.

**Predicted gain [estimated].** SW-2322 says 5 to 20% "by reading", and
marks it a hypothesis. Half of what it described is already done (both
counters in registers), so I'd put it at **1 to 4% on the geomean**, perhaps
5 to 8% on binary-trees. This is the least supported number in the note.

**Cost.** One or two Opus lanes, 60 to 90 minutes each.

**Risks.** A run must stop with the same `E-RESOURCE` at the same point on
both runners; the differential tests check it.

**Measure first.** The tooling exists: `task profile:native -- NAME
--by-instruction` splits generated code's samples by part, and one part
(`Check`) is exactly "the step count, the frame-limit and stack checks
before a call, and the error-flag test after one" (`n1.rs`, `Part`)
**[read]**. Run it on binary-trees, memory-game, octopus, matcher and
dijkstra. If `Check` is under 5% of a program's time on all five, drop the
candidate. The same run gives the `Inc` and `Dec` shares, which settles
whether the borrowing follow-ups (SW-2577, SW-2521, SW-2528) are worth a
lane: Lean's own figure for borrow inference is 1.14× and 1.16× on two
programs and about 1.0× on the rest **[survey]**.

### 2.5 Specialisation stage 1c

**Mechanism.** SW-6685: copies of `Std.Graph.relaxEdges` still apply the
`get` and `set` closures of a `Graph.Costs` record (about 1 M applies), and
dijkstra's other 7.5 M applies are lambda captures in three places.

**Predicted gain [estimated].** 5 to 10% on dijkstra (1b removed 7.9 M of
its applies for 21.8%; 1c would remove fewer, cheaper ones); under 1% on
the geomean.

**Cost.** One Opus lane, about 35 minutes (1b's actual), plus a review.

**Risks.** As 1a and 1b: copies that build more than the original. The
guards exist.

**Measure first.** Nothing new: the `apply-sites` report after 1b is the
measurement. Stage 1 has gone 16.3% then 3.6%; a third stage under 5% is the
signal the survey's stop rule (D4060, not adopted) would have read as
"stop specialising".

### 2.6 Results returned without a cell

**Mechanism.** A function that returns a pair, a record or `Some x` builds a
cell, and its caller usually takes it apart at once. GHC returns such
results in registers (the "constructed product result" half of
worker/wrapper, §5.4). For us it would be a multi-value return in the
bytecode, for both runners, or a copy of the callee specialised to its
caller's `match`.

**Targets.** Unknown. Candidates by reading: `Map.get`'s `Option` in
matcher (15.4% of its time is `Map.Tree.get.%match1`), `withIndex`'s pairs
(SW-2460), the pair a state handler's step returns.

**Predicted gain.** None offered. This is on the list because it is what
GHC and Lean (through inlining) do that we don't, and no report of ours
has counted it.

**Cost.** Counting: 30 to 45 minutes. Building: 4 lanes or more, and it
touches the bytecode's calling convention.

**Measure first.** In the `value-census` build, count cells that are taken
apart by the frame that called the function that built them, by
constructor. Build nothing unless that is over a fifth of a program's cells
on three programs.

## 3. Which first, and why

**A measurement lane, then candidate 1 step 1.**

1. *It follows the rule.* Matt's rule from November is to profile first and
   change only a measured hotspot. Freeing is measured (22% of the core
   ten's time, eight programs); what isn't measured is how much of it is the
   walk's overhead. One lane settles that and the first-measurements of
   candidates 2, 3 and 4 together (§4).
2. *It is general.* It helps every program that allocates, including the
   AoC days outside the core ten, which is the direction D3445 and D3446
   set.
3. *It can't be wrong quietly.* No result, message, step count or (if the
   order is kept) allocation trace changes.
4. *It is cheap enough to be wrong about.* Step 1 is under an hour. If it
   gives 1% and not 4%, little is lost and the freeing bucket is understood.
5. *It doesn't compete with the effects decision.* Whatever Matt decides on
   candidate 2, frees stay; only step 3 (closures) depends on it.

Candidate 2 is the larger prize, and nothing else on this list moves the
two programs that are 59% of the time. It is second only because it needs a
decision, costs four times as much, and its predictions have a poor record.
With the scratch loops rerun, the decision can be made on a number from
today's `main`.

Then 3 (a measured 8% on one program for half an hour), then 4 and 5 by
what the measurement lane says, with 6 kept as a count only.

A realistic total for stage 2 without candidate 2 is **5 to 10%** on the
geomean; with it, **11 to 20%** **[estimated]**. Neither reaches Lean's
neighbourhood: the core ten were 7.57× Lean in time before stage 1, and if
time followed instructions they are about 6× now **[estimated]**. The
survey's view stands that getting under 3× needs effects and probably
one-word values.

## 4. The measurement lane

One Sonnet or Opus lane, about 45 to 60 minutes, on Overmind for the perf
parts; nothing merged but a short review file and, if wanted, the counters
behind the existing `call-counts` feature.

| Measurement | Decides |
|---|---|
| Frees by kind, how many needed the work list, cells per walk (`call-counts` build; disk, expressions, dijkstra, matcher, octopus) | candidate 1: which step first, and its real size |
| SW-2493's `Tick` and `next` loops, as written and emulated in place, on today's `main` | candidate 2: today's floor and the in-place saving, for Matt's decision |
| `sw_global`'s share on all ten from the stage 1a perf data, and which global octopus's hot copy reads | candidate 3: inline read, or hoist in the optimiser |
| `--by-instruction` parts (`Check`, `Inc`, `Dec`, `Call`) on the five programs that are mostly generated code | candidate 4, and the borrowing follow-ups |
| The ten instruction counts on `main` after 1b | the baseline every stage 2 change is judged against (none exists) |

## 5. How four other systems do it

**How these were read.** A research agent fetched each source below on 12
December 2026, converted the PDFs to text and searched the text; the quoted
words are from that text. I did not open them again myself. Lean's files
are today's `master`, not a release. Benchmarks in papers are the authors'
own choice of programs.

### 5.1 Koka

*Reference counting* (Reinking, Xie, de Moura, Leijen, "Perceus: Garbage
Free Reference Counting with Reuse", MSR-TR-2020-42,
[PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2020/11/perceus-tr-v1.pdf))
**[source]**:
- Counts are precise: "a reference is dropped as soon as possible", not at
  the end of a scope. We do this (moves at last use, early drops).
- Drop specialisation and dup/drop fusion at a `match`: "After this
  transformation, almost all reference count operations in the fast path
  are gone." Our `Unpack` of a unique cell is this case.
- Reuse: "where xs is uniquely owned, there are no more reference counting
  operations at all ... the memory of xs is directly reused". We have it,
  also across calls.
- With reuse and specialisation off, the red-black tree benchmark is "more
  than twice" as slow; with them on it is "within 10%" of C++'s `std::map`.
- Allocation is "a customized version of the mimalloc allocator".
- Borrowing is future work there: "we would like to integrate selective
  'borrowing'".

*Reuse, second version* (Lorenzen and Leijen, "Reference Counting with
Frame Limited Reuse", ICFP 2022,
[PDF](https://www.microsoft.com/en-us/research/uploads/prod/2023/07/flreuse.pdf))
**[source]**: reuse is found from the drops, after counts are inserted
("the drop operations signify precisely when a cell may become available
for reuse"), because the first algorithm "is fragile" and Lean's "can lead
to an arbitrary increase in peak memory usage". Nothing here is a speed
lever we lack; it bears on how robust our reuse is under the new
specialiser, not on stage 2.

*Effects* (Xie and Leijen, "Generalized Evidence Passing for Effect
Handlers", ICFP 2021,
[PDF](https://www.microsoft.com/en-us/research/uploads/prod/2021/08/genev-icfp21.pdf);
Xie, Brachthäuser, Hillerström, Schuster, Leijen, "Effect Handlers,
Evidently", ICFP 2020,
[PDF](https://www.microsoft.com/en-us/research/uploads/prod/2020/07/evidently.pdf))
**[source]**:
- The handler is found without a search: "replace the runtime search for a
  handler by indexing with a constant offset".
- Tail-resumptive operations run in place: "we can directly evaluate e on
  the current stack without doing an expensive yield followed by a
  resume." With that switched off the counter benchmark is "10x slower
  than the optimized version".
- How common they are is an expectation, not a count: "we expect the vast
  majority of operations to be tail-resumptive"; the exceptions named are
  asynchronous I/O and ambiguity (our `Each`).
- Code that doesn't pause builds nothing: "if no operation performs a full
  yield, no allocation happens along this path and tail-recursive calls are
  preserved"; otherwise "a resumption is constructed on demand". Inlining
  the bind is worth 25% on the same benchmark. Total functions get no binds
  at all (our empty-row copies).
- Where a real continuation is needed Koka is "about 5x slower than
  multi-core OCaml" (`mstate`); where one is resumed more than once "OCaml
  is about 5x slower than Koka" (`nqueens`).

*What we take.* Candidate 2 is these two mechanisms. Our difference, which
the papers don't face, is that a computation is a value here
(operations-in-place.md §1), hence the consumer link.

*Compiling handlers away* (Schuster, Brachthäuser, Ostermann, "Compiling
Effect Handlers in Capability-Passing Style", ICFP 2020,
[PDF](https://se.informatik.uni-tuebingen.de/publications/schuster20capability.pdf))
**[source]**: for a restricted language where "we always statically know
handler implementations", every handler abstraction is removed at compile
time, with speed-ups "up to 409x" over Koka on one generator benchmark. It
needs the handler in view of the code that performs, and still pays "a cost
that originates from the use of control effects". This is the route D3446
declined; it is recorded here only to say that candidate 2 is not it.

### 5.2 Lean 4

*Counting* (Ullrich and de Moura, "Counting Immutable Beans", IFL 2019,
[PDF](https://arxiv.org/pdf/1908.05647)) **[source]**:
- A borrowed parameter "does not actually keep the referenced value alive";
  inference starts with every parameter borrowed and marks one owned "if x
  or one of its projections is used in a reset, or is passed to a function
  that takes an owned reference". The cost is stated: borrowing a parameter
  "also prevent[s] reset and reuse". Our stage B1 follows this.
- On `const_fold`, "Lean spends only 17% of the runtime deallocating
  memory". That is a useful yardstick for our freeing bucket (10 to 27% on
  seven programs), on a design with the same counting and reuse: the bucket
  will not go to zero.

*Today's compiler and runtime* (`leanprover/lean4` `master`, files fetched
12 December) **[source]**:
- `InferBorrow.lean` still describes the same data-flow analysis and adds
  that it never inserts "a `dec` after a tail call".
- `ExpandResetReuse.lean` "expands pairs of reset-reuse instructions into
  explicit hot and cold paths"; on the hot path the fields' counts aren't
  touched.
- Small objects are allocated by mimalloc (`lean_alloc_small_object` in
  `lean.h`). Our own reading in November found it compiled into the same C
  file, so the fast path is inlined
  ([cell-allocator.md](../proposals/cell-allocator.md) §2) **[survey]**.
- **Freeing uses a work list threaded through the objects being freed**
  (`lean_dec_ref_cold` in `src/runtime/object.cpp`: `push_back` and
  `get_next` keep the list in the object headers; a loop calls
  `lean_del_core` and pops). So a free allocates nothing and never
  recurses. Ours allocates a `Vec` for each free that has a child to
  visit. This is candidate 1, step 1.

*Specialisation* is stage 1's model and is covered in
[lean-runtime-speed.md](lean-runtime-speed.md) §1.1.

### 5.3 OCaml 5

(Sivaramakrishnan, Dolan, White, Kelly, Jaffer, Madhavapeddy, "Retrofitting
Effect Handlers onto OCaml", PLDI 2021,
[PDF](https://arxiv.org/pdf/2104.00250)) **[source]**:
- A handler runs its body on a fibre: "Fibers are allocated on the C heap
  using malloc and are freed when the handled computation returns", with a
  cache of freed stacks.
- Costs measured there: 23 ns to allocate a fibre and switch to it, 5 ns to
  perform and reach the handler, 11 ns to resume, 7 ns to return and free.
  Code inside a handler is ordinary direct-style code with no closure per
  step.
- "our continuations are one-shot, and resuming the continuation more than
  once raises an Invalid_argument exception."
- Programs that don't use effects pay "a mean 1%".

*Why not for us.* A resumption used twice is part of Stitchwort's
semantics (`Each`, the solver's search), and the machine and native code
must agree on every limit and allocation. Fibres would give native code a
second effect runtime that the machine and the playground can't share, and
multi-shot would need stacks copied. Koka's paper puts in-place
tail-resumptive operations level with OCaml's stack switching on the
counter loop ("seem to perform similarly"), so candidate 2 gets the common
case without them.

### 5.4 GHC

- *Known and unknown calls* (Marlow and Peyton Jones, "Making a Fast
  Curry", ICFP 2004,
  [PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/eval-apply-icfp.pdf))
  **[source]**: "known calls are common, and sometimes dominate, but
  unknown calls can be the majority in some programs"; "even unknown calls
  are almost always to an evaluated function with the correct number of
  arguments". We use eval/apply with a cache at each site, as the paper
  recommends; stage 1 turned most unknown calls on five programs into known
  ones. Its per-program table could not be extracted **[unverified]**.
- *Inlining* (Peyton Jones and Marlow, "Secrets of the Glasgow Haskell
  Compiler inliner",
  [PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2002/07/inline.pdf))
  **[source]**: "GHC never duplicates work unless it is sure that the
  duplication is a small, bounded amount." Stage 1a's guard (`Cost`, `Own`)
  is the same rule for allocations.
- *Call-pattern specialisation* (Peyton Jones, ICFP 2007,
  [PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/spec-constr.pdf))
  **[source]**: copies a recursive function for the constructor its
  argument is built with, because "the argument is sometimes
  freshly-allocated, only to be immediately decomposed by the function";
  "a worthwhile 10% on average, with a factor of 10 in particular cases".
- *Worker/wrapper and results in registers*: GHC's worker/wrapper pass is
  the "back-end of strictness analyser" and also uses constructed product
  result information (`compiler/GHC/Core/Opt/WorkWrap.hs`, `master`)
  **[source]**; "a specific instance of the worker/wrapper transformation
  is used to replace boxed data structures by unboxed structures" (Gill and
  Hutton, JFP 2009,
  [PDF](https://people.cs.nott.ac.uk/pszgmh/wrapper-extended.pdf))
  **[source]**. The paper on constructed product results itself was not
  fetched **[unverified]**. Strictness analysis has nothing to give a
  strict language; the half that applies is the result half, candidate 6,
  and call-pattern specialisation is its mirror for arguments. Neither has
  a count behind it here.

### 5.5 The allocator

(Leijen, Zorn, de Moura, "Mimalloc: Free List Sharding in Action",
MSR-TR-2019-18,
[PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2019/06/mimalloc-tr-v1.pdf))
**[source]**: allocation is a pop from a page's free list with "only one
conditional"; the design was "influenced by the allocation workload of the
reference-counted Lean and Koka". It also names the pause when a large
structure dies and supports "deferred decrementing of reference counts".
We use mimalloc; what differs is that Lean and Koka reach its fast path
inline from C, and our frees reach it through Rust's drop code one cell at
a time.

### 5.6 Side by side

| | Koka | Lean 4 | OCaml 5 | GHC | Stitchwort today | Candidate |
|---|---|---|---|---|---|---|
| An operation that answers at once | direct call through the evidence | no effects (monads, specialised) | perform 5 ns, resume 11 ns, on a fibre | no effects built in | a `Call` node, a loop step, a clause apply, a continuation apply: about 5.7 K instructions at the floor in November | 2 |
| Code between operations | plain calls; a closure only on a yield | plain | plain, on the fibre | plain | a closure for every bind | 2 |
| Resuming twice | yes | n/a | no | n/a | yes | kept |
| Higher-order loops | inlining and specialisation | `specialize` | flambda (opt-in) | specialiser, call patterns | stage 1a and 1b | 5 |
| Freeing a dead structure | inline `drop`, mimalloc | work list in the objects, mimalloc inline | tracing collector | tracing collector | a `Vec` work list per free, through Rust's drop | 1 |
| A result that is taken apart at once | inlining | inlining | unboxed by flambda | results in registers | a cell | 6 |
| Per-call bookkeeping | a yield check after effectful calls | none | a stack check in non-leaf prologues | heap and stack checks | a step, a frame limit, an error flag | 4 |

## 6. For Matt

**Reopen operations in place (candidate 2) as stage 2's effect work?**
[rec: yes, after the measurement lane, if its rerun of SW-2493's loops
predicts 25% or more on both parsers; otherwise no]

- *The problem.* Expressions and scan are 59% of the core ten's time and
  35 and 41 times Lean. Stage 1 didn't move them, as predicted. Four fifths
  of their time is outside their own compiled code: the effect runtime,
  generic applies, and allocating and freeing, much of it closures and
  nodes the effect machinery builds. Nothing else on this list reaches
  the first two.
- *The change.* Stages C, D and E of operations-in-place.md: an operation
  whose clause answers and carries on is a direct call where it is
  performed, and a bind builds its closure only when something pauses. It
  works for every ability and handler; it is not specialisation for known
  handlers (D3446) and changes no library code. D3430 stopped it on 8
  November on a 1.3× ceiling; SW-2493 measured the next day that the ceiling
  had counted the machinery's own allocation as the program's. D4059 (12
  December) said to decide once stage 1 was measured.
- *What it should do.* 1.3 to 1.8× on the two parsers, 6 to 14% on the core
  geomean, 15 to 29% of the core ten's total time **[estimated]**; about 5
  to 7 agent-hours. The last estimate for this work was three times too
  high, which is why the recommendation waits for the cheap rerun.

Everything else in the ranking is the orchestrator's to schedule: no
user-visible language, result or limit changes.

## 7. What could not be verified, and what this note didn't do

- No number here was measured for this note. The "after 1b" column and the
  time-weighted bucket shares are arithmetic on earlier reports.
- The stage 0 buckets are self time by symbol name from `perf`, without a
  call graph: which callers the frees and allocations serve is not known.
  Every candidate's first step is the measurement that would say.
- I did not look at why matcher's effect-runtime share rose to 6.0% after
  1a, nor at which global octopus reads.
- The split of the freeing bucket (§2.1) and the size of the per-call
  checks (§2.4) are guesses until measured.
- **Outside sources.** The quotations in §5 were extracted by a research
  agent, not read by me. Not fetched: the PLDI version of Perceus (the
  technical report was), the paper on constructed product results, the
  OCaml manual's effects chapter, GHC's user guide on demand analysis, and
  any per-operation numbers for Effekt or libmprompt. The table of known
  and unknown calls in "Making a Fast Curry" did not extract. The two
  effect-benchmark repositories
  ([effect-bench](https://github.com/daanx/effect-bench),
  [effect-handlers-bench](https://github.com/se-tuebingen/effect-handlers-bench))
  publish programs, not results. Lean's `Specialize.lean` was not re-read
  today.
- In §5.6, the rows "per-call bookkeeping" (Koka, Lean, GHC) and "a
  result that is taken apart at once" (Koka, Lean, OCaml), and flambda in
  the higher-order row, are from memory and the survey, not from a source
  fetched today.
