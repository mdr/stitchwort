# A second set of benchmarks against Lean (SW-7538)

**Status:** design, 23 December 2026. Nothing is built. It builds on
[comparative-speed.md](comparative-speed.md) (the harness and its fairness rules),
[the breadth review](../reviews/SW-2450-benchmark-breadth.md) (candidates, most of which it
keeps), and [native-gap.md](native-gap.md) (why we trail). Numbers are marked **[measured]**
(by me, today, in a `dev/quiet` window, cycles, least of 3), **[log]** (from
`docs/performance/log.md` or `docs/reviews/SW-7460-probes/gap-2026-12-23.json`) or
**[estimated]**. Facts about Lean are marked **[web]** with the source in §9, or **[not
verified]**.

## 0. The half page

**What we'd compare.** Sixteen new programs, each written in Stitchwort and in Lean, built with
`stitchwort build --native --optimize` and with `lake build`, and measured in processor cycles.
They cover what the present fifteen don't: maps with text keys, text processing, arrays changed
in place, closures, streams, big numbers, floats in records, state and failure, handlers that
resume more than once, generic code over interfaces, a 350-line interpreter and one more AoC day.

**The fairness rule, in one sentence.** *Each side is written as a competent user of that
language would write it, with the same algorithm and the same kind of data structure, and like
is paired with like: an ability against the monad a Lean programmer would use for the same job,
plain code against plain code; every row says which it is, and a pair that mixes the two is
shown but never counted in a mean.*

**Why the rule matters.** I wrote one loop three ways in both languages. In Lean the plain
loop, `StateM`, `StateT` over `Except` and `for` with `let mut` all cost the same (0.30 G
cycles: its compiler removes the monad). In Stitchwort the plain loop is 0.52 G (1.75 times
Lean), the same loop with `State` is 12.4 G (41 times), and with `State` and `Fail` 80.7 G (265
times) **[measured]**. So "how far behind Lean are we" has no one answer: it is under 2 on plain
code and can be over 40 on effect code that handler removal doesn't reach. A table that hides
which is which misleads in whichever direction suits the reader.

**The programs.** "Style" is ours/theirs: P plain, E effects (ability or monad), L library.
Expected ratios are of cycles, with `--optimize`, **[estimated]** unless marked.

| # | Program | What it shows | Style | Set | Expect (× Lean) |
|---|---|---|---|---|---|
| 1 | countdown | one `State` operation in a tight loop | E/E | open | 41 **[measured]**: lose badly |
| 2 | collatz | small-number arithmetic; `Partial` against `partial def` | P/P | open | 1.5 to 2 |
| 3 | fannkuch | small arrays flipped in place | P/P | open | 2 to 4 |
| 4 | n-body | floats in records, `sqrt` in the inner loop | P/P | open | 0.8 to 1.5: may win |
| 5 | deriv (Lean's own) | pattern matching over a larger type, `Int`, text compare | P/P | open | 1.5 to 2.5 |
| 6 | unionfind (Lean's own) | state and failure around an array changed in place | E/E | open | 10 to 50: lose badly |
| 7 | nqueens | a handler that resumes several times (`Each`); Lean has no counterpart | E/P, mixed | open | 3 to 10 |
| 8 | k-nucleotide | a map with text keys at scale | L/L | open | 3 to 5 tree against tree; 5 to 10 against Lean's hash map: lose badly |
| 9 | logsum | text: split lines, read numbers, group, format a report | L/L | sealed | 3 to 6 |
| 10 | pipeline | closures and `map`/`filter`/`fold` chains over lists and arrays | L/L | sealed | 2 to 4 |
| 11 | validate | failure caught and recovered a million times | E/E | sealed | 5 to 30: lose badly |
| 12 | stream-take | lazy streams (`Stream` against Lean's iterators) | L/L | sealed | 3 to 10 |
| 13 | bigfact | big × big multiplication and printing a 99,000-digit number | P/P | sealed | 1 to 4 |
| 14 | generic | one algorithm over an interface, at three instances | P/P | sealed | 3 to 6 |
| 15 | interp | a small language's lexer, parser and evaluator, about 350 lines | E/E | sealed | 5 to 20 |
| 16 | aoc-day | 2024 day 22 as it stands in `aoc/` (bit operations, a map of 4-tuples) | L/L | sealed | 3 to 6 |

**What it would tell us.** (1) Whether months of work on the core ten made Stitchwort faster
or only made those ten faster: the new set's ratio beside the core ten's 1.90 **[log]**, at
the same commit, before anyone tunes for it. (2) The size of the effect gap on code that isn't
a parser, which nothing measures today. (3) Where we lose for reasons we haven't looked at:
text keys, interfaces, streams, failure. Half the set stays "sealed": in the repository, but
never profiled or named in a speed lane's brief, so it keeps answering (1).

**Three present pairs fail the rule**: expressions, scan and dijkstra pair our library and
ability code with hand-written Lean loops (§2.3). They stay, labelled as mixed.

## 1. What the comparison is for

There are three possible purposes, and one set can't serve all of them.

| Purpose | Needs | Who looks |
|---|---|---|
| Steering compiler work | few programs, profiled daily, stable history | speed lanes |
| Checking the gains are general | programs nobody has tuned for | Matt, at milestones |
| A claim others can check | fair pairs, sources shown, losses shown | outsiders |

**Recommendation: the new set is for the second, and is built so the third is possible.** The
core ten keep steering. Reason: the ten have been profiled function by function since
November (the log's entries name them in almost every heading), and the wide five were added in
November for this purpose but have since been steered by too (rbmap, const-fold and mapops
appear in the 23 December entries). There is no longer any program whose speed is a prediction
rather than a result.

**Keeping part unseen.** In a repository every agent can read, "unseen" can't mean secret. It
doesn't need to: a benchmark is spoiled by being *optimised against*, not by being read. Three
ways:

- **A. Sealed by convention, in the repo (recommended).** `set = "sealed"` in
  `programs.toml`. The rules: no speed lane's brief names a sealed program; `bench:instructions`,
  `gap.py`'s successor and `--profile` runs leave the sealed set out unless `--sealed` is given;
  only the milestone measurement (stage 6) passes it. The report gives each sealed program's
  ratio, nothing below that (no profile, no hot function). When a sealed program is opened to
  find out why it is slow, it moves to `set = "general"` in the same commit and a new program
  is written to replace it. A test checks that no file under `docs/performance/` names a sealed program. Cost: it relies on briefs; a lane that greps can read the
  sources, but has no numbers to aim at.
- **B. Outside the repo** (a folder on Overmind). Truly unseen, but unreviewed, unversioned
  with the compiler, and it rots at the first syntax change. Rejected.
- **C. No sealed set; write fresh programs at each milestone.** Honest and simple, but each
  milestone costs a lane, and the numbers can't be compared between milestones. This is the
  fallback if A leaks.

**The first run is the real hold-out.** Whatever is decided, all sixteen are unseen today. The
first measurement is recorded before any change is made for them, and that table is kept for
good (`bench/compare/history.toml`, keys `general_*` and `sealed_*`).

## 2. What makes a pair fair

The rule is in §0. Its parts, each with the reason:

| Question | Rule | Why |
|---|---|---|
| Same algorithm, or each language's natural way? | Same algorithm and complexity; natural code within that. Where natural code differs *in kind*, both are shown as separate rows (a twin), never blended | "natural" alone lets either side win by choosing an algorithm; "identical" alone measures programs nobody writes |
| Library against library, or written out? | Library against library where both have the structure (`Map` against `Std.TreeMap`: both balanced trees). Where Lean's natural choice is a different structure (`Std.HashMap`), that is a second row, labelled, outside the mean | our persistent tree against their hash table is a true cost to users, but it is a library gap, not a compiler gap, and the two should not be read as one |
| Checks | Each side's defaults as shipped. Ours keeps its step, frame and depth limits; Lean keeps `Nat` overflow to big numbers and `xs[i]!` bounds checks. No `unsafe`, `uget`, `USize` indexing or `@[inline]`/`@[specialize]` added for speed in Lean; no switch that removes a limit in ours | the limits are part of what a user gets. They cost 0 to 4% today and 8 to 30% once the code is tight **[log: native-gap.md §0]**, so they will matter later and should stay visible |
| Number types | The same meaning on both sides: `Nat` with `Nat`, `Int` with `Int`, `Float` with `Float`. Lean's `UInt64` only where the program needs wrap-around and ours writes `% 2^64`; then the row is marked "fixed-width" | both `Nat`s are unbounded, small ones unboxed (Lean: 63 bits **[web]**). A Lean port on `UInt64` against our `Nat` would compare a missing feature, which is worth one labelled row (in `logsum`'s hash, §4), not a hidden factor in many |
| Big numbers | As each ships: ours `num-bigint` (`crates/rt/Cargo.toml:11`), Lean's GMP **[web, partly: §9]** | a library difference again; `bigfact` is there to show it, `pidigits` is already 1.10 **[log]** |
| Text | Each side's text type, read as characters through its library. No `ByteArray` in Lean unless ours also works on bytes | Lean strings are UTF-8 bytes with byte positions **[web]**; `scan` and `expressions` today read a `ByteArray` in Lean (§2.3) |
| Arrays in place | Both sides written so the array has one owner; the Lean port is checked with `dbgTraceIfShared` and ours with the allocation count | both languages update in place only when unshared **[web]**; a port that copies by accident measures the mistake |
| Start-up, input, output, exit | As now: input on stdin, read whole; the `null` program's cycles subtracted; output under 100 lines except `logsum`, which is there to measure output; whatever each does at exit | start-up is 7 M cycles against 20 M **[log]**, in our favour and irrelevant at 1 G |

**Compiler flags: is `--optimize` against `lake build` like for like?** Nearly.

- Ours: clang on the C that `crates/native/src/c_backend` writes, with `-O1 -std=gnu11
  -fno-strict-aliasing -fwrapv -fstack-usage -fno-stack-protector -fno-unwind-tables
  -fno-asynchronous-unwind-tables`, two fixed registers on arm64 (`crates/native/src/clang.rs:32-45`).
  The runtime library is Rust, built `--release`.
- Lean's: C through `leanc` with `-O3 -DNDEBUG`, Lake's `release` build type, which is the
  default **[web]**. On this machine `leanc --print-cflags` adds `-fstack-clash-protection
  -ffp-contract=off -fdata-sections -ffunction-sections -fvisibility=hidden` **[measured: ran it]**.
- Both are each tool's one optimised mode, so the pair is "what a user gets". `-O1` against
  `-O3` is not a handicap we impose: `-O2` gave our C the same speed
  (`clang.rs:31`, SW-7460), and Lean's C runs as fast at `-O1` as at `-O3` (native-gap.md §0).
- Not alike, and to record in each report: which clang each side ran (ours is `clang` on the
  PATH or `STITCHWORT_CLANG`; which compiler nixpkgs' `leanc` calls I did **[not verify]**),
  and that Lean's reference-counting operations are inline C from `lean.h` while most of ours
  are calls into the Rust library. The second is our design, not unfairness.
- Lean version: the harness pins 4.34.1 (`bench/compare/lean/lean-toolchain`); the newest
  release is 4.37.1, 17 December 2026 **[web]**. A claim made outside should use the newest.

### 2.3 Which present pairs fail the rule

Read from the Lean ports (`bench/compare/lean/Compare/*.lean`) and native-gap.md §0 item 2:

| Program | Ours | Lean's | Verdict |
|---|---|---|---|
| expressions | `Std.Parse` (an ability) over `Text` | hand-written functions over a `ByteArray` and a position (`Expressions.lean:32-48`) | **fails twice**: E against P, characters against bytes. The fair rows exist already: `expressions-plain` against Lean is P/P (1.66 on 22 Dec **[log]**) |
| scan | `Std.Parse` over `Text` | `Id.run do` loops over a `ByteArray` (`Scan.lean:7-36`) | **fails twice**, the same way; `scan-plain` is the P/P row (0.61 **[log]**) |
| dijkstra | std's `Graph.distances` | the search written out over `Std.TreeSet` (`Dijkstra.lean`) | **fails**: library against written-out. Lean has no graph library in `Std` to pair with **[not verified]**, so the fair row is a written-out twin of ours |
| matcher, disk, octopus, bridge, memory-game | records, lists, `Map`, arrays | `HashMap`, `TreeMap`, `Array`, `let mut` loops | pass on a reading of the Lean side only; I did not read our five programs line by line |
| binary-trees, pidigits, spectral-norm, const-fold, rbmap, rbmap-ck, mapops | same code shape both sides | | pass |

With `--optimize` they are at 3.83, 2.01 and 2.80 **[log]**; only disk (3.43) is as far
behind. They are honest measurements of "our idiomatic program against a good Lean
program", and should stay; they are not measurements of the compiler, and the table should say
so (D4160).

## 3. Effects

**The one-sentence rule:** *pair an ability with the monad a Lean programmer would write for
the same job, and plain with plain; a row whose two sides differ in kind is "mixed" and is
never in a mean.* The pairings:

| Ours | Lean's fair partner | Notes |
|---|---|---|
| `State` | `let mut` in a `do` block where the state stays in one function; `StateM`/`StateT` where it crosses functions | `for` becomes `ForIn.forIn`, and `let mut`/`return` are translated "similarly to the way that `StateT` would" **[web]**; all cost the same in §3.1 |
| `Fail` | `Except`/`ExceptT`, or `Option` | |
| `IO` | `IO` | |
| `Parse` | a parser monad written in the program (30 lines: state, failure, choice), as Lean users do; not hand-written index loops | Lean's own parser combinators are in `Std.Internal`, so not a public library to pair with **[not verified beyond the name]** |
| `Each`, any handler that resumes more than once or not at the tail | **none.** Lean has no handlers and no captured continuations. The nearest idiom is a list of results or explicit backtracking | always a mixed row; the table says "no counterpart" |
| `Partial` | `partial def` | both opaque to the checker and compiled as plain recursion (Lean generates code from the definition as written, for `partial` and for well-founded recursion alike **[web]**) |
| `decreasing` measure, fuel | well-founded recursion, fuel | the same; ours passes fuel at run time where Lean's proof is erased, so fuel rows are marked |

**When a mixed pair is worth having.** Only as a *twin* beside a fair pair, as
`expressions-plain` is today: the same Stitchwort program written plainly, so that E/E divided
by P/P is the price of the abstraction, and P/P is the backend. So: every E/E program in the
new set also gets a plain Stitchwort twin where one can be written in under an hour (countdown,
validate, unionfind; not interp).

**How the table shows it.** One column, `style`, with two letters (ours/theirs) from P, E, L,
and the means printed per style, never across (layout only: the first row is §3.1's, the
means are made up):

```
program      style   native+opt   lean     ratio
countdown    E/E     12.39 G      0.30 G   41.0
collatz      P/P      …            …         …      partial
nqueens      E/P*     …           …         …      * mixed: no Lean counterpart
mean P/P (n=7) 1.9   mean L/L (n=5) 3.9   mean E/E (n=4) 18    mixed: not averaged
```

### 3.1 The experiment

`docs/reviews/SW-7538-probes/`: add `i * i % 7` into a sum modulo 1,000,000,007 for i below
20,000,000. Stitchwort from this lane's compiler with `--optimize`; Lean 4.34.1. Cycles,
least of 3, a run of size 1 subtracted **[measured]**:

| Written as | Stitchwort | Lean | Ratio |
|---|---:|---:|---:|
| plain recursion with an accumulator | 0.521 G (3.9 G instructions) | 0.298 G | 1.75 |
| `State.modify` / `StateM` `modify` | 12.39 G (70.9 G instructions) | 0.302 G | 41 |
| `State` and `Fail` / `StateT Nat (Except String)` | 80.69 G (413 G instructions) | 0.304 G | 265 |
| `for` with `let mut` | (no such form) | 0.300 G | |

- Lean's four are within 2%: its compiler specialises the monad's instance away (instance
  arguments are specialised by default **[web]**).
- Ours costs about 3,500 instructions per `State.modify` and 20,000 per step with `Fail`
  beside it. I did not find out why (whether handler removal declines this shape, or the
  second ability defeats it); that is a finding to file, not part of this design. It may be
  that another way of writing it is fast. That is itself what a user would meet.
- Peak memory is 3 MB against 5 MB on every row, so nothing leaks or builds up.
- The cost is the same per step at every size (0.5, 1 and 2 million steps: 3,550 and 20,670
  instructions a step **[measured]**), so it is a constant price, not something that grows.

## 4. The set

Sizes aim at **0.3 s or more for Lean and about 20 s at most for the slower side**, not at
0.5 to 2 s for both, since an effect row can be 40 times Lean. Every program takes its size
as an argument; `expected.txt` is written from the Lean program and must match ours byte for
byte, plus the independent check named below. Lean files copied from `leanprover/lean4` are
Apache-2.0 and keep their header; Benchmarks Game and effect-handlers-bench (MIT **[web]**)
programs are written fresh from the task's description, nothing copied.

**Open (may steer work once the first run is recorded):**

1. **countdown** (E/E). Count down from N with `State.get`/`put`; effect-handlers-bench's
   `countdown`. New cost: one tail-resumptive operation, nothing else. Lean: `StateM`. Check:
   prints 0 and the number of steps. N = 20,000,000 (Lean 0.3 s). Plain twin: yes. Expect 41
   **[measured on its near twin, §3.1]**.
2. **collatz** (P/P, partial). Longest Collatz chain below N. New: small `Nat` multiply,
   divide and compare with no allocation; `Partial` against `partial def`. Check: 837799 at
   N = 1,000,000 (Project Euler 14, well known); N = 3,000,000. Expect 1.5 to 2, from the plain
   loop's 1.75.
3. **fannkuch** (P/P). Benchmarks Game fannkuch-redux: permutations of 1..n, prefix flips in
   place. New: many small arrays written in place, index arithmetic. Check: the Game's
   published output for n = 7 (`228` and `Pfannkuchen(7) = 16`); run at n = 10. Expect 2 to 4.
4. **n-body** (P/P). Benchmarks Game n-body: five bodies as records of `Float`, `sqrt` per
   pair per step (`Float.sqrt` exists now, `Float/Float.sw:302`). New: floats inside records
   and an array of records. Check: the Game's energies for 1,000 steps (-0.169075164,
   -0.169087605); run at 2,000,000 steps. Expect 0.8 to 1.5 (spectral-norm is 0.83 **[log]**),
   worse if a record of floats is boxed field by field.
5. **deriv** (P/P, partial). Lean's `tests/compile_bench/deriv.lean` unchanged (SW-2457): the
   derivative of x^x ten times. New: a larger type with many overlapping patterns, `Int`,
   text equality on variable names. Ours needs a measure or `Partial` for `add`/`mul`: use
   `Partial`, the direct partner of Lean's `partial`. Check: Lean's printed counts. Size 10,
   or 9 if memory needs it. Expect 1.5 to 2.5, near const-fold's 1.27 **[log]**.
6. **unionfind** (E/E). Lean's `tests/bench/unionfind_clean.lean` **[web: the file is listed
   there]** (SW-2457): union-find over an array inside a state-and-failure monad. New: an
   array that must stay unshared while it lives in a handler's state. Ours: `State` and `Fail`.
   Check: Lean's output. Lean's size is 3,000,000; ours may need 300,000. Plain twin: yes.
   Expect 10 to 50, and worse if the array is copied each step: the row most likely to
   embarrass us.
7. **nqueens** (E/P, mixed). All solutions for n queens with `Each` (a choice resumed once
   per column). Lean: backtracking over a list of placements, the Koka suite's shape. Says
   plainly "no Lean counterpart". Check: 14,200 solutions at n = 12. Expect 3 to 10.
8. **k-nucleotide** (L/L). Benchmarks Game (SW-2457): count every k-mer (k = 1, 2, 3, 4, 6,
   12, 18) of a DNA text made by a fixed-seed generator at run time. `Map Text Nat` against
   `Std.TreeMap String Nat` (the fair row) and against `Std.HashMap` (a second row, outside the
   mean). Check: the three agree, and the k = 1 counts sum to the length. 1,000,000 bases.
   Expect 3 to 5 and 5 to 10.

**Sealed:**

9. **logsum** (L/L). A generated log of 300,000 lines (`time level key=value …`): split,
   read numbers, total per key and level, sort, print a 2,000-line aligned report, and a
   64-bit FNV hash of the report (ours `% 2^64` on `Nat`, Lean's twice: `Nat` in the fair row,
   `UInt64` in a "fixed-width" row). New: splitting, `toNat`, building text, output volume.
   Check: totals also summed while generating. Expect 3 to 6.
10. **pipeline** (L/L). Over 2,000,000 numbers: `map`, `filter`, `zip`, `foldLeft`, `sortBy`
    with a comparator closure, and a function built by composing 50 closures. New: closure
    calls and intermediate lists, which the core ten avoid. Lean's `List`/`Array` functions,
    no hand fusion on either side. Check: a closed-form sum for the first stages. Expect 2 to 4.
11. **validate** (E/E). A million generated records, one in ten invalid; each is checked by
    code that `Fail`s three calls deep, caught per record with `Fail.toResult`, errors counted
    by kind. Lean: `Except String`. New: installing a handler a million times, and the failing
    path. Plain twin (`Result` by hand): yes. Check: counts known from the generator. Expect 5
    to 30.
12. **stream-take** (L/L). The first 3,000,000 values of a generator, mapped and filtered,
    summed lazily: ours `Std.Stream`, Lean's `Std` iterators **[web: `iterators.lean` is in
    Lean's benchmark folder; I did not read its API]**. The weakest pair: the two libraries
    are built differently (ours re-walks in doubling blocks, `Stream/Stream.sw:14-21`). If a
    reviewer can't call it like for like, it becomes a mixed row. Expect 3 to 10.
13. **bigfact** (P/P). 25,000! by a product tree, then its decimal digits' sum. New: big ×
    big multiplication and big-number printing, where GMP has faster algorithms than a simple
    library; pidigits only multiplies big by small. Check: digit sum against Python's. Expect
    1 to 4.
14. **generic** (P/P). Fast exponentiation and polynomial multiplication written once over a
    `Ring`-like interface, run at `Int`, integers mod p, and 2 × 2 matrices; a sort over
    records by a derived `Ord`. Lean: type classes, which it specialises by default **[web]**.
    New: interface dictionaries at run time. Check: Fibonacci by matrices against the direct
    loop. Expect 3 to 6.
15. **interp** (E/E). A real program: lexer, parser (`Std.Parse`) and evaluator for a small
    language with integers, `let`, functions and closures, environments in a `Map`, errors by
    `Fail`, run on a 60-line program (naive fib 27 and a sieve). About 350 lines a side. Lean:
    a parser monad and `ExceptT`/`StateM`. Check: fib 27 = 196418. Expect 5 to 20.
16. **aoc-day** (L/L). 2024 day 22 as it stands in `aoc/` (2,000 pseudo-random steps for
    each of 1,500 buyers, xor and shifts, a map keyed by four changes), input repeated to
    size. Chosen because SW-2450 §2.4 named it and no log entry profiles it. Lean: ported by
    the same rule as the other AoC days. Check: the committed answer at repeat 1. Expect 3 to 6.

**What I expect overall [estimated]:** P/P mean near the core's 1.9; L/L 3 to 5; E/E above 10.
If P/P comes out near 3, the core ten's gains were fitted. If E/E comes out under 5, handler
removal is more general than §3.1 suggests.

## 5. Measuring and reporting

| Measure | How | Reported |
|---|---|---|
| **Cycles** (the ratio's basis) | macOS `/usr/bin/time -l`, "cycles elapsed"; least of 5, the runners alternating within each round, `null` subtracted (as `gap.py` does) | every row |
| Instructions | the same run, "instructions retired" | every row; steady under load, so the before/after measure |
| Peak memory | the same run, "maximum resident set size" | every row; it costs nothing more, and rbmap-ck's size was set by memory, not time |
| Wall time | hyperfine, only for a table meant for outsiders, on a quiet Overmind | milestone only |
| Compile time | wall, once, cold cache, both sides | its own table, never in a ratio |
| Executable size | bytes, stripped | its own table |

- **Summary number: one per style, none overall.** Geometric means for P/P, L/L and E/E, each
  with its count; mixed rows listed, not averaged. Reason: §3.1's three rows have a geometric
  mean of 27, which describes none of them.
- **One derived number for purpose (2):** the new set's P/P and L/L mean divided by the core
  ten's, at the same commit. Near 1 means the gains were general.
- **How often.** Open set: with the core ten, whenever a speed lane measures. Sealed set:
  at milestones only (after a named piece of compiler work lands, or monthly), by one command,
  with the table going to the performance log.
- **Into the harness.** `programs.toml` gains `set = "general" | "sealed"`, `style = "E/E"`,
  and `lean = "Compare.Name"` so two entries can share a Stitchwort file (as the twins share an
  input). `compare.py` prints the style column and the per-style means, and skips `sealed`
  without `--sealed`. `gap.py` moves to `bench/compare/cycles.py` behind `task bench:cycles`,
  takes `--set`, and adds the instruction and memory columns it already has the data for.
  Python ports are optional for the new set (the harness already shows SKIP).

## 6. Who writes the Lean, and how we know it is good

- **Lean's own files first**, unchanged (deriv, unionfind): nobody can say we wrote them slow.
- **The rest: a Sonnet lane writes both sides** from this note's rules, each Lean file opening
  with a comment naming the idioms it uses and the reference page for each.
- **Then a reviewer who isn't trying to win**: an Opus paper lane whose brief is "make each
  Lean program as a Lean maintainer would want it; report every change that would make it
  faster or more idiomatic", with no Stitchwort numbers in the brief. Its checklist: the
  generated C (`.lake/build/ir/`) has no boxed number in a hot loop and no call made twice
  (the README's CSE warning); `dbgTraceIfShared` is silent on every array and string in a loop;
  no `xs[i]!` where `for x in xs` would do; `Std.HashMap`/`TreeMap` as the docs use them; a
  20-minute attempt to speed each one up by rewriting, with any gain over 10% adopted.
- **The same in reverse** for ours: the orchestrator's usual review, plus the rule that the
  Stitchwort side is the style the guide teaches, not a tuned one.
- **Before anything is said outside**, one Lean user who is not us reads the Lean sources
  (D4159).

## 7. Decisions for Matt

**D4157: what is the new set for?**
- *Problem.* Every program we measure against Lean has been tuned for, so we can't tell
  whether Stitchwort got faster or those programs did.
- *Change.* Sixteen new programs; the first run recorded before any tuning; eight then
  "sealed": in the repo, run only at milestones, never profiled or named in a speed brief, and
  replaced when one is opened up.
- *What it should do.* Give a number that stays a prediction. Estimated cost: 5 agent-hours
  to build, about 10 minutes of machine time a milestone.
- *Options.* (a) all sixteen open, as the wide set was; (b) eight sealed by convention;
  (c) no standing set, fresh programs each milestone.
- **[rec: (b). (a) is spoiled within a month, as the wide five were; (c) costs a lane each
  time and its numbers can't be compared between milestones.]**

**D4158: the fairness rule.**
- *Problem.* The same loop is 1.75 or 41 or 265 times Lean depending on whether it uses
  abilities, and today's table mixes both kinds in one mean.
- *Change.* Like with like (ability against monad, plain against plain, library against the
  same kind of library), every row labelled, means per kind, mixed rows shown but not averaged.
- *What it should do.* Nobody can read a compiler number as an effects number or the reverse.
- *Options.* (a) like with like, labelled; (b) each language's natural program, one mean (the
  present rule, D3342); (c) the identical algorithm written plainly on both sides only.
- **[rec: (a). (b) hides a 20-fold spread in one figure; (c) measures only the backend and
  says nothing about the language people will write.]**

**D4159: what may be said outside.**
- *Problem.* "1.9 times Lean" is true of ten tuned programs, three of them mixed pairs.
- *Change.* No single figure is quoted outside. What may be published is the whole table (all
  rows, losses included, both sources linked, Lean version and flags stated), after a Lean
  user outside the project has read the Lean side.
- *What it should do.* A claim that survives a Lean developer reading it.
- *Options.* (a) nothing outside for now; (b) the whole table after an outside read; (c) a
  headline mean.
- **[rec: (b), and (a) until the outside read has happened.]**

**D4160: the core ten's headline.**
- *Problem.* expressions, scan and dijkstra fail the rule (§2.3): they measure our library
  and ability code against plain Lean loops, and the core mean counts them as compiler rows.
- *Change.* Keep the ten and their history as they are, label those three "mixed", and print
  beside the core mean a second one in which each is replaced by its like-for-like row
  (`expressions-plain`, `scan-plain`, and a written-out dijkstra twin).
- *What it should do.* The steering number keeps its history; the honest compiler number sits
  next to it. On 22 December's figures the swap would move the mean from 3.15 to about
  2.2 **[estimated from native-gap.md §0 and §1, without `--optimize`; dijkstra's twin taken
  as 2.6 times faster]**.
- *Options.* (a) two means, as above; (b) rewrite the three Lean ports with a parser monad and
  a library-shaped search, breaking the history; (c) leave it.
- **[rec: (a).]**

**Calls I made:**
- Cycles are the basis of every ratio; wall time only for outside tables.
- Python is optional for the new set.
- No Koka or OCaml runner now; the multishot row is mixed and says so.
- Lean's own files are used unchanged, `@[specialize]` and all; ports we write add none.
- Lean stays at the harness's pinned version for steering; a published table uses the newest.
- Defaults on both sides for every check and limit; no "limits off" column.
- qsort is left out (fannkuch covers arrays in place); liasolver too (interp is the real program).
- Sealed means "not optimised against", enforced by briefs and one test, not secrecy.
- Each E/E program gets a plain Stitchwort twin where it takes under an hour.
- The §3.1 finding is filed as a ticket and not investigated here.

## 8. Tickets to file

Estimates are agent time, from the SW-2455 and SW-7242 ports (two to four programs a lane in
under an hour) and scaled by the 0.33 median.

| Stage | Work | Model | Estimate | Checks it runs |
|---|---|---|---|---|
| 1 | Harness: `set`, `style`, `lean` keys; per-style means; `--sealed`; `gap.py` to `bench/compare/cycles.py` with instructions and memory; the test that sealed names stay out of the log and briefs | Sonnet | 40 min | `test_compare_partial.py`, `test_instructions.py`, a new `test_cycles.py` |
| 2 | Open A: countdown, collatz, fannkuch, n-body, with countdown's plain twin | Sonnet | 45 min | `task bench:compare:check -- NAMES` |
| 3 | Open B: deriv, unionfind (Lean's files), nqueens, k-nucleotide (absorbs SW-2457) | Sonnet | 60 min | the same |
| 4 | Sealed A: logsum, pipeline, validate, stream-take, with validate's twin | Sonnet | 60 min | the same |
| 5 | Sealed B: bigfact, generic, aoc-day (Lean port of 2024 day 22) | Sonnet | 45 min | the same |
| 6 | interp, both sides | Sonnet | 60 min | the same |
| 7 | Lean review (§6), paper | Opus | 40 min | none |
| 8 | Fixes from the review | DeepSeek | 20 min | `bench:compare:check` |
| 9 | First measurement on a quiet machine, the table into the performance log and `history.toml`, findings filed | Sonnet, on Overmind | 30 min | `task bench:cycles -- --sealed` |

Stages 2 to 6 touch separate folders and can run side by side after 1. File now, separately:
**`State` in a loop is 41 times Lean, and 265 with `Fail` beside it** (§3.1; reproducer
`docs/reviews/SW-7538-probes/loop.sw`): find out whether handler removal declines it.

## 9. Sources, and what I couldn't verify

- Lake's build types and flags (`release` is the default; `-O3 -DNDEBUG`):
  `leanprover/lean4`, `src/lake/Lake/Config/LeanConfig.lean`, read 23 Dec 2026.
- Releases (v4.37.1 latest, 17 Dec; v4.38.0-rc2, 19 Dec): github.com/leanprover/lean4/releases.
- Lean's benchmark folders: `tests/compile_bench/` (deriv, qsort, rbmap…, iterators, liasolver)
  and `tests/bench/` (`unionfind_clean.lean`, other languages' versions): GitHub listings, the
  first possibly cut short.
- `Nat` at run time (63 unboxed bits, otherwise a heap object), strings (UTF-8, byte positions,
  in place when unique), arrays (in place when unique; `xs[i]!` panics, `set` takes a proof and
  makes no check), reference counting and reuse, `do` notation (`for` to `ForIn.forIn`; `let
  mut` and `return` "similarly to" `StateT`/`ExceptT`), recursive definitions (code is
  generated from the definition as written; `partial` is opaque to the kernel): the Lean
  language reference, lean-lang.org/doc/reference/latest, pages "Natural Numbers", "Strings",
  "Arrays", "Reference Counting", "Syntax" under monads, "Recursive Definitions".
- `@[specialize]`: instance arguments fixed across recursion are always specialised; function
  arguments when the attribute is given: lean-lang.org/doc/api/Lean/Compiler/LCNF/SpecInfo.html.
- effect-handlers-bench: MIT, eleven programs, no Lean: github.com/effect-handlers/effect-handlers-bench.

**Not verified:**
- That compiled Lean programs use GMP for big numbers: the reference names GMP, but in the
  passage I read it was about the kernel, and the runtime header I tried was a 404.
- Which C compiler nixpkgs' `leanc` runs, and its version against ours.
- How Lean handles deep recursion (I believe a guard page and "Stack overflow detected", from
  forum threads only), so the "checks" row says nothing firm about Lean's stack.
- Lean's iterator API (stream-take) and whether `Std` has a public parser library.
- Our five core programs marked "pass on a reading of the Lean side only" (§2.3).
- Every "expect" figure in §0 and §4 except countdown's.
- The Benchmarks Game's licence: nothing is copied from it, so it wasn't needed.
