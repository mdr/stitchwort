# SW-6654: stage 0, specialisable applies and ceiling test B

Stage 0 of [native-strategy-survey.md](../proposals/native-strategy-survey.md) §6:
two of its measurements, on the core ten of `bench/compare` (12 Dec 2026, `main`
at 46e60e64c, Speedwell, under other load).

**Verdict: stage 1 is go.** Specialisation on function arguments as wide as Lean's
`specialize` would remove at least half of all applies of function values on 5 of
the 10 programs (memory-game, octopus, matcher at 97 to 100%, dijkstra 67%, disk
63%), which meets the rule "at least half the applies on at least half the
programs". Two of the other five (pidigits, binary-trees) make almost no applies
at all (11,004 and 80), so on the programs where applies happen at all it is 5 of 8.
The three below the line (expressions, scan, bridge) are the parser programs. Most of
their applies are the effect runtime's, which stage 1 doesn't touch (D4059).

**Ceiling test B: the code generator isn't the lever.** Lean's C for our ports at
`-O1` runs within 1.2× of `-O3` on 9 of 10 programs, 1.07× in geometric mean
(octopus 1.31× is the exception). `-O0` is 4.7× slower than `-O3`.

## 1. Specialisable applies

### How it was measured

A counting build, the cargo feature `apply-sites` (`crates/rt/src/apply_sites.rs`;
off by default, so normal builds are unchanged):

- **Static classification.** When the optimised IR is compiled to bytecode, every
  `Expr::Apply` is classified by where its head comes from in its body: a function
  written there, a parameter of the enclosing global (or a field of one, such as a
  method read from a dictionary), a lambda's capture, a lambda's parameter, a
  field of data, or a call's result. A global's parameter is *known* if every call
  of the global passes a lambda, partial application, global function, constructor
  (a dictionary) or a known parameter or capture of the caller. That's the greatest
  fixpoint, so recursion passing the parameter on keeps it known. A lambda's capture
  is known in the same way, over the closures made of it. Only bodies the entry
  reaches count, and a reuse copy (`[reuse]`) gets its original's calls.
- **Specialisable** means the head is known in this sense: a function written in the
  same body, a known parameter (recursive global or not), or a known capture.
  That is Lean's scope (capturing closures, partial applications of locals,
  dictionaries built from locals, no cap on copies).
- **Run-time counts.** `stitchwort run --machine` with `STITCHWORT_APPLY_SITES=1`
  counts every `Apply`/`TailApply` instruction by site. It also counts every apply
  the runtime makes itself (effect continuations, handler clauses, state steps,
  host calls, over-application) by the machine's source line. Native code runs
  the same bytecode, so its program-site applies are the same. Its effect runtime
  is the shared one in `effect.rs`, whose apply counts were not checked against
  the machine's.
- Every run's output matched `expected.txt`, and every apply instruction run had a
  class (the report checks both).

### Results

| Program | Applies in all | At program sites | By the runtime | Specialisable | Share of all | Share of program sites |
|---|--:|--:|--:|--:|--:|--:|
| pidigits | 11,004 | 3,999 | 7,005 | 3,999 | 36% | 100% |
| binary-trees | 80 | 24 | 56 | 24 | 30% | 100% |
| memory-game | 30,002,190 | 30,002,075 | 115 | 30,002,031 | **100%** | 100% |
| dijkstra | 17,651,998 | 17,559,689 | 92,309 | 11,867,496 | **67%** | 68% |
| octopus | 42,829,033 | 42,824,961 | 4,072 | 42,823,207 | **100%** | 100% |
| disk | 31,834,533 | 22,834,506 | 9,000,027 | 20,134,500 | **63%** | 88% |
| expressions | 99,549,196 | 36,141,840 | 63,407,356 | 10,178,100 | 10% | 28% |
| scan | 117,026,088 | 40,377,620 | 76,648,468 | 10,124,604 | 9% | 25% |
| matcher | 93,988,374 | 91,655,963 | 2,332,411 | 90,786,286 | **97%** | 99% |
| bridge | 52,688,556 | 32,043,749 | 20,644,807 | 20,910,599 | 40% | 65% |

Counted over program sites alone, it is 8 of 10.

The hot sites that the widened specialiser would make direct are mostly library loop
helpers given a lambda or partial application that captures locals:
`Std.Nat.iterate` (memory-game, 30M), `Std.Nat.sumFrom` and the lambdas of
`Position.countAround` (octopus, 20M + 13M), `Std.Map.Tree.get` given the `Ord`
dictionary's compare and `List.flatMap` given a lambda (matcher, 59M + 12M),
`Map.Tree.insertWith`/`remove` (disk), and `List.any` (bridge, 18M).

### What stays generic, and why

The share of each program's applies that stays generic, by cause:

| Program | Generic applies | Effect runtime: continuations, clauses, state steps | Lambda parameter (mostly a handler clause's continuation) | Parameter not known at every call | From data or a call's result | Host calls, over-application |
|---|--:|--:|--:|--:|--:|--:|
| pidigits | 7,005 | 86% | 0% | 0% | 0% | 14% |
| binary-trees | 56 | 82% | 0% | 0% | 0% | 18% |
| memory-game | 159 | 70% | 15% | 9% | 4% | 3% |
| dijkstra | 5,784,502 | 2% | 0% | 98% | 0% | 0% |
| octopus | 5,826 | 70% | 15% | 8% | 7% | 0% |
| disk | 11,700,033 | 77% | 15% | 0% | 8% | 0% |
| expressions | 89,371,096 | 71% | 15% | 14% | 0% | 0% |
| scan | 106,901,484 | 72% | 19% | 7% | 2% | 0% |
| matcher | 3,202,088 | 73% | 18% | 0% | 9% | 0% |
| bridge | 31,777,957 | 65% | 15% | 20% | 1% | 0% |

- **Effects** are most of what stays generic: the runtime popping a bind's
  continuation (`eff_run`), calling a handler clause (`eff_call`) and stepping a
  state handler, plus the clause applying its continuation (the "lambda parameter"
  sites, nearly all in `Std.Parse.runFrom`'s clause lambdas). In the parsers the
  "parameter not known" sites are also effects: `Std.List.spanOnto`'s predicate
  and `Std.List.stripPrefixBy`'s equality arrive inside a parse operation that
  `runFrom`'s clause takes apart. Only a specialiser that can also see the handler
  (D4059's question) would reach these.
- **dijkstra**'s 5.8M are ordinary code. `Std.Pair.compareWith`'s second
  comparison is known at some calls only (2.5M). Parameters known at no call
  (3.1M) are mostly in `Aoc.Common.boxEnter` (1.0M), which is itself passed as a
  function value, and `Std.Graph.relaxEdges` (1.0M). The report also weighs each
  such parameter by how many of its run-time calls came from callers passing a
  known function. That "run-time split" counts `relaxEdges` as fully known and
  moves dijkstra from 67% to 79%. It changes no other program.

### What this could not measure, and where it may be off

- **It counts applies, not time.** Whether removing them buys stage 1's 15% in
  instructions is stage 1's own gate. A direct call is still a call unless it is
  inlined, and the closure allocations a copy also removes are not counted.
- **Optimistic in two ways.** It doesn't require Lean's "fixed" parameter (passed
  unchanged in the recursion). A recursion that passes a *new* lambda each time
  counts as known, where Lean wouldn't specialise it. And a size budget may decline
  some copies. Neither showed up in the hot sites listed above, all of which pass
  the function on unchanged.
- **Pessimistic in one.** A parameter known at some calls but not all counts as
  generic in the table. Only dijkstra had one of these that mattered (2.5M).
- Measured on the machine (`run --machine`). The native runner's apply caches
  change how an apply costs, not how many there are.
- Counted once per program (a count doesn't vary between runs).

## 2. Ceiling test B: Lean's C at -O0, -O1 and -O3

### How it was measured

`lake build` of the ten ports (`bench/compare/lean`, Lean 4.34.1 from
`nix develop .#compare`), then each program's generated C
(`.lake/build/ir/Compare/<Name>.c`) compiled with the toolchain's `leanc` (clang
21.1.8) at `-O0`, `-O1` and `-O3` with `-DNDEBUG` (Lake's own flags are
`-O3 -DNDEBUG`), and linked by `leanc`. Each compile and each run three times,
`nice -n 19`, median. Every run's output matched `expected.txt`. Only the program's
own C changes level: Lean's runtime and its `Init`/`Std` libraries are prebuilt at
`-O3`. The program's C does hold Lean's specialised copies of the library loops and
maps it uses. The machine was under other load (5-minute load 5 to 15), which shows
in the first of each three runs (about 0.2 s slower). The medians drop it.

### Results

| Program | Run -O0 (s) | Run -O1 (s) | Run -O3 (s) | -O1 / -O3 | -O0 / -O3 | Compile -O0 / -O1 / -O3 (s) |
|---|--:|--:|--:|--:|--:|---|
| pidigits | 1.027 | 1.021 | 1.053 | 0.97 | 0.98 | 0.17 / 0.23 / 0.25 |
| binary-trees | 4.919 | 0.678 | 0.587 | 1.15 | 8.4 | 0.17 / 0.21 / 0.22 |
| memory-game | 2.993 | 0.838 | 0.822 | 1.02 | 3.6 | 0.17 / 0.21 / 0.22 |
| dijkstra | 0.929 | 0.125 | 0.115 | 1.09 | 8.1 | 0.26 / 0.57 / 0.72 |
| octopus | 1.844 | 0.199 | 0.153 | **1.31** | 12.1 | 0.18 / 0.29 / 0.31 |
| disk | 3.415 | 0.486 | 0.460 | 1.06 | 7.4 | 0.27 / 0.60 / 0.72 |
| expressions | 2.349 | 0.456 | 0.447 | 1.02 | 5.3 | 0.18 / 0.27 / 0.28 |
| scan | 1.096 | 0.368 | 0.366 | 1.00 | 3.0 | 0.17 / 0.25 / 0.26 |
| matcher | 3.061 | 0.528 | 0.488 | 1.08 | 6.3 | 0.19 / 0.31 / 0.35 |
| bridge | 1.381 | 0.576 | 0.558 | 1.03 | 2.5 | 0.16 / 0.21 / 0.22 |
| **geomean** | | | | **1.07** | **4.7** | |

Linking took 0.55 s at every level.

- `-O1` is within 1.2× of `-O3` on 9 of 10 and 1.07× in geometric mean, so by
  the survey's rule the code generator's quality isn't the lever for this kind of
  code. The basic optimisations that `-O1` already does (register allocation,
  inlining of small helpers, removing redundant loads) are worth 2.5 to 12× over
  `-O0` (pidigits, whose time is in GMP, not at all). That gap is between no optimisation and a little, not between a little
  and a lot. Cranelift's optimisation level is closer to `-O1` than to `-O0`
  [inferred, not measured here].
- Compile time: `-O3` costs 1.1 to 1.4× `-O1`, at 0.2 to 0.7 s per program for
  the program's C alone, plus a 0.55 s link. That is on top of Lean's own
  elaboration and C generation, which this didn't time.

## Not done

- Ceiling test A (`set_nat` against October's hand translation) was optional and
  not done.
- No wall-clock comparison with Stitchwort's native code here: Overmind's
  `bench:compare` baseline (SW-6653) has it.

## Reproducing

```
CARGO_TARGET_DIR=target/apply-sites cargo build --release -p stitchwort-cli --features apply-sites
cd aoc && STITCHWORT_APPLY_SITES=1 ../target/apply-sites/release/stitchwort run --machine Aoc.Year2020.Day19.main < ../target/compare/inputs/matcher.txt > /dev/null
# STITCHWORT_APPLY_SITES_DEBUG=NAME also prints, at compile time, what every call
# passes to each parameter of the globals whose names contain NAME.
```

The report's first lines give the totals, then a table by class, the runtime's
applies by `machine.rs` line, and the top 25 sites.
