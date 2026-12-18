# Compiled speed: a rethink (SW-7238)

18 December 2026, Fable, a paper lane with a few small probes. Matt's ask:
"how do we move forwards? What are our best tactics for identifying possible
performance improvements? I think we need a bit of rethink."

Every number is marked **[measured]** (with where and when) or
**[estimated]**. Numbers marked "today" were taken for this note on
Speedwell with the release binary of `main` at `f514f35e0`, at a machine
load of 16 to 18, so their times are rough and their instruction counts are
solid. Sources are listed in §8.

## 0. The short version

- **Where we are.** Compiled programs are about 1.8 times CPython's time and
  7.6 times Lean's on the ten core programs (12 December, before
  specialisation). Nobody has timed the comparison since specialisation
  landed; instruction counts say about 20% better.
- **What the history says.** Changes that removed a whole layer of work
  (specialisation, compiled handler dispatch, fixing a library routine) gave
  20 to 55%. Changes that made a layer cheaper (allocator paths, freeing,
  operations in place) gave 0 to 3%, usually a third of what was predicted.
  Predictions made by measuring a hand-written version on the real program
  were right to within a few points; predictions made from profile shares
  or from step counts were not.
- **The new measurement.** I wrote 2020 day 18's parser by hand as plain
  functions (the same algorithm as the Lean program we compare against) and
  ran it on our own native backend. It takes **11 times fewer instructions
  and about 13 times less time** than the `Std.Parse` version
  **[measured today]**. That puts it at roughly 2 times Lean, not 35 times
  **[estimated, across two machines]**. So on the two programs that are 59%
  of the core ten's time, the backend is not what is slow. What is slow is
  that effectful code runs through a run-time mechanism, and plain code
  does not.
- **What follows.** Stop making the effect machinery cheaper. Aim at making
  it disappear at compile time where the handler is in view, which is how
  Lean treats monads. Decide each step by writing by hand what the compiler
  would produce and timing it on the real program before designing
  anything.
- **This evening:** one timed comparison on Overmind, and one Opus lane
  that hand-translates the real `Std.Parse` parsers into plain code, to
  split the 11 times into "the machinery" and "the library's algorithm".
  Four questions for Matt are in §7.

## 1. Where we are

The last timed comparison is 12 December on Overmind (`task bench:compare`,
main at `29d2f6244`, SW-6653 §1) **[measured]**. It was taken before
specialisation landed.

| Set | native / CPython | native / Lean |
|---|---:|---:|
| Core ten, 8 Nov | 5.46 | 23.06 |
| Core ten, 10 Nov | 1.80 | 7.59 |
| Core ten, 12 Dec | 1.80 | 7.57 |
| Wide five, 12 Dec | 0.31 | 2.61 |

By program on 12 December, times Lean: pidigits 0.6, binary-trees 2.4,
memory-game 2.9, matcher 8.5, disk 8.8, bridge 10.1, dijkstra 11.2, octopus
11.7, expressions 34.9, scan 41.1 **[measured]**. Expressions and scan take
47 of the core ten's 80 seconds.

Since then **[measured, instructions only]**: specialisation stages 1a and
1b took the core ten down 19.4% (matcher and octopus 54%, dijkstra 25%,
the two parsers 0%), and cheaper freeing another 1.4%. If time followed
instructions we would be near 6 times Lean **[estimated]**. Nobody has run
the timed comparison since, so we don't know. `bench/compare/history.toml`
stops at 10 November.

The gap closed from 23 times to 7.6 times in three days of November and has
not moved in time since, mostly because little compiled-speed work was done
between 10 November and 12 December.

## 2. What we tried and what happened

Changes are in native instructions unless marked as time. "Basis" is how
the prediction was made.

| Idea | Predicted | Basis | Measured | Verdict |
|---|---|---|---|---|
| Specialisation 1a and 1b (Dec) | 1.2 to 1.5 times on the core | counted the calls it would remove | core −19%; matcher −55%, octopus −54%, dijkstra −25%; parsers 0% | held, at the low end |
| Compiled handler dispatch (Nov) | parsers −11 to −15% | profile shares | −25 to −30%; a spike had said −24 to −29% | the spike was right, the shares 2 times low |
| Reuse across calls (Nov) | dijkstra −4 to −10% | a scratch program | −11% | held |
| Record update takes a unique record apart (Nov) | mapops −48% | a scratch program | −47.8% | held |
| Library fixes (`minOr`, `many`, the O(1) grid, `Ord.byKey`) | none stated | a profile pointing at one routine | −12 to −56% on the programs using them | large, cheap |
| Borrowed parameters (Nov) | mapops −9%, dijkstra −2.5%, memory-game −14% | a dry-run counter | −6.4%, −1.5%, −19.3% | ranking right, sizes off by a third |
| Effect allocation R1 to R3 (Nov) | −4.9 to −6.8% together | objects × a guessed cost each | −6.9% and −6.2% | held; the cost per object was 100 to 229, not 140 |
| Cell cache (Nov) | binary-trees −25 to −35% time | profile share | −30% instructions, −10.6% time | a third, in time |
| Compact values, two words (Nov) | 1.3 to 2 times, then a model's 1.09 | other languages, then a model | experiment: 1.09 | not built; the first figure was 4 times high |
| Fused Map balance (Nov) | −30% a level | reading the code | −0.17% | nothing |
| Operations in place, stage C (Nov) | 2 to 3 times with D | profile shares | effect steps 3 to 26 times fewer, time 1.04 to 1.11 times | stopped |
| The same, rebuilt (Dec) | −38 to −54% | a hand emulation of one small loop, times operation counts | effect steps 2.3 and 3.2 times fewer, time −1.4% and +0.1% | shelved (D4076) |
| Cheaper freeing, first step (Dec) | −3.5 to −6% | profile share | −1.35%; time flat on scan | a third |
| `Unpack` (Dec) | 7% of the profile | self time of one instruction | −0.2% | nothing |

What the table says about our predictions:

1. **A hand-written version timed on the real program is reliable.** The
   dispatch spike, the reuse scratch and the record-update scratch were all
   within a few points of what was built.
2. **A count of events is reliable; its price is not.** We count calls,
   objects and steps accurately. Turning a count into time has been wrong
   by up to 2 times either way, and "steps" have no fixed price at all:
   stage C removed two thirds of the effect steps for no time.
3. **A profile share is a ceiling, not a forecast.** "X is 25% of the
   time" has delivered a third of X or less five times out of six (it
   beat the share once, on handler dispatch), because the replacement also
   costs something. Stage C's in-place path
   cost 1.2 to 1.5 times the loop work it replaced (SW-6653 §8).
4. **An emulation that leaves part of the mechanism out is worse than no
   prediction.** The December gate passed at 38 to 54% because the
   emulated loop had no allocation or freeing in it. The real thing had.
5. **Instructions are not time.** About a third of the instruction saving
   reached time when what was removed was cheap, fast-path work; all of it
   did when whole work was removed (compact-values.md §7.1). Twice time moved 15% with instructions
   unchanged (SW-2523, SW-2559).
6. **Removing a layer beats thinning it.** Every result over 20% removed
   work outright: a call that became direct, an algorithm that stopped
   doing something. Every attempt to do the same work with cheaper
   run-time machinery gave 0 to 3%.

## 3. Where the time goes now

### 3.1 What the existing profiles show

From SW-6653 §3, §5 and §6 (Overmind, `perf`, 12 December) **[measured]**:

- **Programs with no effects in the hot path** (binary-trees, memory-game,
  dijkstra, octopus, matcher): about two thirds to 98% of the time is now
  the program's own generated code. The rest is freeing (up to 15%),
  allocating (up to 9%) and calls of function values (up to 9%). These
  were 2.4 to 11.7 times Lean on 12 December; the three that
  specialisation helped should be nearer 4 to 8 now **[estimated]**.
- **Programs that parse** (expressions, scan; bridge is 80% parsing, disk
  44%): the program's own code is a fifth. Freeing is 25 to 27%, the
  effect runtime 23%, allocating 10 to 11%, calls of function values 11%.
- pidigits is big-number arithmetic in a library, and faster than Lean.

### 3.2 Two profiles taken today

macOS `sample` on `stitchwort run --native` for expressions and scan (one
8-second sample each; the script is in `docs/reviews/SW-7238-probes/`)
**[measured today]**. It agrees with Overmind's shares and adds who is
responsible:

| | expressions | scan |
|---|---:|---:|
| inside a runtime helper, not the program's own code | 70% | 75% |
| freeing | 32.7% | 33.0% |
| of which, freeing a closure and what it holds | 16.0% | 13.0% |
| the effect loop and everything it calls | 21.4% | 19.1% |
| allocating | 8.8% | 10.8% |
| calling a function value | 7.1% | 9.2% |

About half of all freeing on the parsers is freeing closures: the
"what to do next" that every effectful step builds and throws away.

### 3.3 The same program written without effects

The Lean programs we compare the parsers against are not parser-combinator
programs. They are hand-written scanners over bytes (SW-2492 noted this in
November). So I ported the Lean algorithm for expressions to Stitchwort as
plain functions over a list of characters (`expressions-pure.sw` in the
probes folder), and ran all versions natively on the real input repeated 90
times, three runs each, interleaved. Figures have each version's start-up
on a three-line input taken off **[measured today]**:

| Version | instructions | user time | against the plain version |
|---|---:|---:|---|
| `Aoc.Year2020.Day18.main`, with `Std.Parse` | 77.9 G | 5.96 s | 11.4 times the instructions, 13.5 times the time |
| the plain version, recursion marked `{Partial}` | 28.2 G | 1.88 s | 4.1 times, 4.3 times |
| the plain version, recursion on fuel | 6.8 G | 0.44 s | 1 |

All three print the same answers. What this shows:

- **The backend is fine on plain code.** At the benchmark's size the plain
  version would take about 13.6 G instructions against Lean's 6.1 G
  (SW-2493), about 2.2 times **[estimated: our count is on Apple silicon,
  Lean's on Overmind]**. That is the same distance as binary-trees and
  memory-game, and my version still builds a list cell for every character
  where Lean indexes bytes.
- **Of the 35 times on expressions, about 11 is the price of writing the
  parser with effects and `Std.Parse`, and about 2 to 3 is everything
  else.** No amount of work on the code generator, value layout or
  allocator reaches the 11.
- **`Partial` alone costs 4 times.** The middle row differs from the last
  only in using `{Partial}` recursion where the last uses fuel. Partial
  recursion runs as data stepped by the runner, with a closure per call.
  No AoC day or benchmark uses `Partial` in its hot path (0 of 113 files),
  which may be because people learnt to write fuel.
- In the plain version's own profile (thin: 252 samples), 47% is generated
  code and 35% freeing.

### 3.4 What we don't know

- **The time comparison after specialisation.** Needs `task bench:compare`
  on a quiet Overmind (about 35 minutes with three runners).
- **How much of the 11 times is the effect machinery and how much is the
  library's algorithm.** `Std.Parse` backtracks, keeps marks and tries
  alternatives one by one; the plain version does none of that. November
  scratch variants suggest the algorithm share is large: dispatching on
  one character took 63% off expressions, and a different `findAll` took
  89% off scan, both still using effects **[measured, 9 Nov, never
  landed]**. Lane A in §6 measures this.
- The plain version on Overmind beside Lean's, so the "2.2 times" is one
  machine's number.
- Whether scan, bridge and disk split the same way. Expected, not
  measured.

## 4. Method: how to find the next improvement

The process below is the one that produced our accurate predictions,
written down so it is used every time.

1. **Pick the target from time, on the fixed set.** The core ten and wide
   five stay. The decision measure is wall time from `task bench:compare`
   on a quiet Overmind; instruction counts (`task bench:instructions --
   --save A --against B`) are the quick check between timed runs. Steps,
   effect counts and allocation counts explain results; they never decide.
2. **Add twins to the set.** For each effect-heavy program, keep a second
   version of the same algorithm written as plain functions (today's probe
   is the first). The ratio between twins is the "abstraction tax", and it
   is the number an effects change is trying to move. The ratio of the
   plain twin to Lean is the backend gap. Reporting the two separately
   stops us aiming backend work at a gap that isn't the backend's.
3. **Profile by cause, with call stacks.** Self-time buckets told us
   "freeing is 25%"; stacks told us half of it is closures. Tools:
   `task profile:native` (samply, Speedwell), `dev/perf_buckets.py` and
   `dev/perf_parts.py` (Overmind), `dev/samply_by_source.py`, the
   `call-counts` build, and `sample` with `dev/sample_cuts.py` for a
   two-minute look at any `run`.
4. **Before designing, build the ceiling by hand.** Write, in Stitchwort,
   what the compiler would produce for one real benchmark, and time it on
   the real input. If the change is in the runtime and can't be written in
   Stitchwort, build the thinnest spike on a branch and time that. Never
   extrapolate from a small loop multiplied by counts.
5. **Write the prediction down first.** Each ticket states, before the
   build: the programs, the expected time change, and the number below
   which we stop. Use the hand-written figure times the share of the
   program it covers. If the only basis is a profile share, predict a
   third of the share.
6. **Kill rule.** If the spike or first stage gives under half the
   prediction on the real program, stop, write up why, and don't polish.
   A result that only lowers a count without moving time is a "no".
7. **Keep score.** One table in the performance log: prediction, basis,
   result. §2 is its first version.

What exists: everything in steps 1 and 3. What's missing: the twins in
`bench/compare` (two files and two entries in `programs.toml`), a timed
run since 12 December, an interleaved time mode for one program on two
builds (SW-6779, backlog), and the score table.

## 5. Candidate directions, ranked

### 5.1 Effectful code compiled to plain code when its handler is in view

- **What.** Today an effectful function builds a description of what to
  do, and a loop in the runtime carries it out, for every operation of
  every ability. Where the compiler can see which handler will answer
  (after specialisation it usually can: `Parse.run` wraps the parser), it
  would instead make a copy of the function for that handler, with each
  operation a direct call of the handler's clause, the handler's state an
  ordinary argument, and "what to do next" just the next line. A clause
  that resumes twice or later, a handler not in view, and a computation
  stored as a value keep today's path. It is general: any ability, any
  handler, user-written or std's. The specialiser that landed in December
  is the machinery; this teaches it about handlers.
- **Evidence.** §3.3: 11 times on expressions between the two ways of
  writing it. One `Tick` operation costs 3,232 instructions against 49 for
  a plain loop turn (SW-6653 §7.1; compiled-handler-dispatch.md). The two
  parsers are 59% of the core ten's time; bridge and disk are half
  parsing. The strategy survey found the same in every fast language it
  looked at: Lean specialises monadic code, and Koka, Effekt and Eff avoid
  reaching a handler at run time (native-strategy-survey.md §0).
- **Why this is not stage C again.** Stage C kept the run-time mechanism
  and added a faster path through it. This removes the mechanism from the
  compiled code. It is §2's lesson 6.
- **Expected gain [estimated].** The ceiling is the twin ratio: 11 times
  on expressions. A compiler pass will not reach a hand-written scanner,
  and some of the 11 is the library's algorithm. My guess is 2 to 5 times
  on expressions and scan, 1.3 to 2 times on bridge and disk, nothing
  elsewhere; confidence low until lane A reports. That is 17 to 37% on the
  core geomean and a third to a half of its total time.
- **Cost.** A design note (Fable, with the soundness of the fallback and
  agreement between the machine and native code), then 4 to 6 Opus lanes.
  The largest piece of compiler work on this list.
- **Cheapest experiment first.** Lane A: translate the real `Std.Parse`
  parser of expressions into plain code by hand, mechanically, keeping the
  library's algorithm (its marks, its alternatives, its failure), as the
  pass would. Time it against today's and against the hand-written one.
  **Go if it is 3 times faster than today or better on both parsers; stop
  if under 2.** About an hour, no compiler change.
- **Needs Matt:** yes (Q1). D3446 and D4059 declined known-handler work in
  November as parser-specific.

### 5.2 `Std.Parse`'s own algorithm

- **What.** Whatever lane A attributes to the library and not to the
  machinery: choosing an alternative by its first character instead of
  trying each, and how `findAll` skips noise.
- **Evidence.** The November scratch variants: −63% on expressions, −89%
  on scan **[measured, 9 Nov]**. They were rewrites of the two programs
  and were not taken into the library. Whether the library can do the
  same for every parser, with no new API, is for the lane to say.
- **Expected gain [estimated].** 1.5 to 2.5 times on the two parsers if
  the November figures still hold on today's `main`; medium confidence,
  because they were measured on the real programs.
- **Cost.** 1 to 2 Opus lanes each; the parser's proofs may need
  re-proving, which is the real cost.
- **Cheapest experiment first.** Rerun the two scratch variants on today's
  `main` (30 minutes; SW-2492 has them).

### 5.3 `Partial` recursion as ordinary recursion

- **What.** A `{Partial}` function that only calls itself compiles to a
  plain recursive function that counts its steps, not to data stepped by
  the runner.
- **Evidence.** §3.3: 4.1 times, measured today on one program.
- **Expected gain.** Up to 4 times on code whose hot loop is partial. Zero
  on today's benchmarks, because none is. It matters for what users write
  first (a `while`-style loop), and for the roguelike.
- **Cost.** A short design note, then 1 to 2 Opus lanes, in the shared
  middle so both runners agree.
- **Cheapest experiment first.** Done (the probe pair). Next: one real
  partial program, to confirm on code we didn't write for the purpose.
- **Needs Matt:** Q2, since where a runaway program stops could change.

### 5.4 The backend on plain code

- **What.** The remaining 2 to 3 times against Lean on programs with no
  effects: three-word values, freeing through a generic routine, a check
  on every call.
- **Evidence.** Generated code is 63 to 98% of those programs; freeing is
  35% of today's plain probe. Against that: compact values measured 1.09
  times; the per-call checks are under 3.5% except on binary-trees
  (11.8%); the first freeing step gave 1.35%.
- **Expected gain [estimated].** 5 to 15% over several lanes; each piece
  has measured small.
- **Verdict.** Not now. Keep the cheap, already-filed items (global reads,
  SW-6725: 8% on octopus) as filler. Revisit when the twins show the
  backend gap is the larger one.

### 5.5 Not recommended

- More work on the effect loop, its allocation, or operations in place as
  designed: three attempts, 0 to 3% each after November's first wins.
- A C or LLVM backend: Lean's own C loses only 1.07 times from `-O3` to
  `-O1` on these programs (SW-6654), and §3.3 says the code generator is
  not the gap.

## 6. Recommendation

This evening, in this order. None changes the compiler.

- **Overmind, no model needed: the timed comparison.** `task
  bench:compare -- --runners native,cpython,lean` on today's `main`, the
  machine quiet. First result: where we are after specialisation, appended
  to `history.toml`. Also run the two probes there beside Lean's
  expressions, to replace §3.3's cross-machine "2.2 times".
- **Lane A, Opus, about an hour: the mechanical twin.** Hand-translate
  expressions' and scan's real parsers to plain code as a handler-aware
  specialiser would, keeping `Std.Parse`'s algorithm. First result: a
  three-row table for each (today, mechanical, hand-written), which splits
  the gap into machinery and library and gives 5.1 its go or stop.
- **Lane B, Sonnet, 30 minutes: rerun the November library variants** on
  today's `main` (5.2), and add the twins to `bench/compare`. First
  result: two numbers and two new rows.

Then, by what lane A says:

- Mechanical twin 3 times or better: a Fable design note for 5.1, with
  Q1 answered, then build in stages, each with its prediction from the
  twin.
- Under 2 times: the gap is the library; do 5.2 and drop 5.1.
- In between: 5.2 first, then measure again.

5.3 waits for Q2. 5.4 stays as filler.

## 7. Questions for Matt

- **Q1: May the compiler remove a handler it can see, for any ability, as
  the main direction for compiled speed?** [rec: yes, if lane A shows 3
  times or better on both parsers]
  - The problem: effectful code runs an order of magnitude slower than the
    same code written plainly (11 times on expressions, measured).
  - The change: the specialiser copies an effectful function for the
    handler around it, so operations become direct calls. General, not
    parser-specific; everything it can't see keeps today's path. This
    reopens D3446 and D4059 with new evidence.
  - What it should do: 2 to 5 times on the parsers **[estimated, low
    confidence until lane A]**.
- **Q2: May a `{Partial}` loop run as ordinary recursion, even if the
  exact step at which a runaway program is stopped changes?** [rec: yes]
  - The problem: marking a loop `Partial` makes it 4 times slower than the
    same loop on fuel (measured), so the natural way to write a loop is
    the slow one.
  - The change: partial recursion compiles to a plain loop that still
    counts steps and still stops; results don't change.
  - What it should do: up to 4 times on partial-heavy code; nothing on
    today's benchmarks.
- **Q3: Should the comparison report two numbers, the backend gap (plain
  Stitchwort against Lean, same algorithm) and the abstraction tax
  (idiomatic Stitchwort against its plain twin), with the goal stated on
  the tax?** [rec: yes; goal: effectful code within 2 times of its plain
  twin]
  - The problem: "7.6 times Lean" mixes a 2 to 3 times backend gap with an
    11 times cost of our own abstractions, so proposals have been judged
    against a number that doesn't say which of the two they move.
  - The change: twin programs in the benchmark set; two headline numbers.
  - What it should do: every future proposal says which number it moves.
- **Q4: Adopt §4's rule that no compiled-speed change is built until its
  ceiling has been measured by hand on a real benchmark, and that a first
  stage under half its prediction stops?** [rec: yes]
  - The problem: of our last five larger efforts, three (operations in
    place twice, cheaper freeing) came in at a third of their prediction
    or less, and a fourth (compact values) was stopped by its experiment.
  - The change: a hand-written or spike measurement before each design,
    a stated stop number, and a score table.
  - What it should do: an hour's probe replaces a day's build when the
    idea is wrong. Today's probe took 15 minutes.

## 8. Sources and limits

- Read in full: `docs/reviews/SW-6653-stage0-baseline.md`,
  `docs/research/speed-stage2.md`, the summary and stage table of
  `docs/proposals/operations-in-place.md`, the summary and decisions of
  `docs/proposals/native-strategy-survey.md`, tickets SW-6733, SW-6723 and
  SW-6724.
- Collected for me by three research agents, which I did not re-read line
  by line: the other native, effect-runtime, reuse, allocator and
  compact-values notes and reviews named in the brief, the performance
  log's native entries, and the performance epic's tickets. §2's rows for
  November come from their reports.
- Today's measurements are one machine under load, one input, three runs.
  The profiles are one sample each. The plain probe is my port of the Lean
  algorithm, over a character list, not a tuned program.
- Probes and the profile script: `docs/reviews/SW-7238-probes/`. To
  repeat §3.3, from `aoc/`: `/usr/bin/time -l stitchwort run --native
  Aoc.Year2020.Day18.main < INPUT`, and the same with each probe file,
  where INPUT is `aoc/inputs/2020/day18.txt` repeated 90 times with a
  newline between copies.
