# Natural code, nearly as fast as plain code (SW-7482)

22 December 2026, Fable. A study with probes and a plan; nothing here is built.
It follows [native-gap.md](native-gap.md) (SW-7456) and
[leaner-native-code.md](leaner-native-code.md) (SW-7470).

**[measured]** is today, on Speedwell, with `main` at `626fdfea99` (the short
path for freeing cells, SW-7476, is in), the ordinary build (`build --native`,
Cranelift), least of two runs, every program's output checked. Figures are
instructions, in G (thousands of millions), which hold under load. **[from the
study]** is one of the two notes above. **[estimated]** is my own reckoning.
Probes: [SW-7482-probes](../reviews/SW-7482-probes/README.md).

## Correction, 22 December, after SW-7487: stage B is withdrawn, and D4152 with it

**Fusion by proved rules doesn't reach enough code, so I withdraw it and its
question. Intermediate lists are not cheap, but no remedy for them should be
built now.** Stage A, D and the compiled-code stages go first; a list pass
is looked at again afterwards, with the test in §3a. The rest of this note
stands, with the changed passages marked.

- **Rules fail their own test.**
  [SW-7487](../reviews/SW-7487-pipeline-sites.md) read all 416 pipeline
  sites: a dozen rules wholly fuse 28%, forty 48%, and 8% of the
  formatter's. My line was half.
- **An intermediate list costs about 140 instructions an element today**
  [measured, `list-cost.sh`], with cheap freeing in. Walking a list and
  adding its numbers costs 93. So a list between two cheap steps doubles
  the work; between costly steps (a map insert, a parse) it is lost in them.
- **Reusing the cells doesn't make it cheap.** A list nobody else holds,
  mapped and summed, costs 127 an element over the fused loop, against 144
  when the cells can't be reused [measured]. The cost is in writing, reading
  and testing the cell, not in getting it. That is compiled-code cost, and
  leaner-native-code's stages will lower it.
- **One mechanism would reach most sites, and it isn't rules:** the optimiser
  copying a function that walks a list for the std function that feeds it,
  the program's own recursion included. Its ceiling is 70% of sites (78% in
  `aoc/`, 47% in the formatter), against 28% [from the sites file]. It needs
  no language feature and touches no proof. It is a research-grade pass:
  §3a.
- **So no question for Matt.** A pass in the optimiser with results unchanged
  is the orchestrator's call (D3447).

## 1. The answer

**No, the gap isn't fundamental, and most of it isn't a gap to Lean at all.**
Lean pays the same price for the same style. I wrote memory-game in Lean the
way our program is written (a `Game` record rebuilt each turn by a helper):
Lean runs 1.60 times its plain port's instructions. Ours runs 1.59 times our
plain twin's. Lean's disk with our list-building search: 1.24 times its port;
the same change costs us 1.17 times [all measured]. Lean does no fusion of list
pipelines and doesn't unpack records in loops. Its ports are fast because Lean
programmers write loops over arrays with `for` and `let mut`, and that is its
natural style.

So we can't get there by copying Lean. To make pipelines and records nearly
free, our compiler has to do things Lean's doesn't. Three changes cover most
of what I measured:

1. **A loop's record carried as its fields** (the optimiser; no library or
   proof changes). memory-game spends 37% of its instructions building and
   taking apart `Game`, disk 5% on a running pair.
2. **Intermediate lists removed** (withdrawn as "fusion by proved rules": see
   the correction above and §3a). disk spends 15% on the lists of one search;
   dijkstra 9% on lists of edges.
3. **Std's `Graph.distances` doing less**: it keeps two arrays of boxed
   options where one array of numbers will do (11% of dijkstra), and ends by
   building a `Map` of every vertex, at 1,800 instructions an entry, for a
   caller that reads one (another 11%).

The parser library is a fourth, and the largest: after its handlers are
compiled away, `Std.Parse`'s own lists and notes are still 53% of expressions
and 44% of scan [measured]. That work is already under way
([handler-removal.md](handler-removal.md), D4136).

**What I expected and didn't find:** tree lookups where an index would do
(dijkstra's costs are already in an array, SW-2394), and closures or
dictionaries passed at run time (5% of dijkstra, nothing on memory-game: the
specialiser of SW-2135 and SW-6662 already removes them).

| Natural program over its plain twin, instructions | today | after 1 | and 3 |
|---|---:|---:|---:|
| memory-game | 1.59 | 1.0 | |
| disk | 1.61 | 1.5 (1.2 to 1.3 with lists removed) | |
| dijkstra | 2.14 | 2.1 (1.9 with lists removed) | 1.7 (1.5) |

Today's column is measured. The other is today's less the parts each stage
removes, each part measured by a hand-made variant; a real compiler pass will
get somewhat less.

## 2. Where each program's extra work goes

Each row makes one more change towards the plain twin, so the parts add up to
the gap. All [measured], in G.

### memory-game (2020 day 15)

| | G | |
|---|---:|---|
| **natural** | 12.96 | |
| the turn's helper is handed the whole `Game`, so the record can't be reused | −0.82 | a record taken apart in another function |
| `Game` is built and taken apart every turn (132 instructions a turn) | −3.97 | a record rebuilt in a loop |
| **plain twin** | 8.17 | |
| Lean's port | 2.09 | |
| Lean written our way | 3.35 | |

The function passed to `Nat.iterate` costs nothing: writing the loop out by
hand is 0.2 G slower. Parsing is too small to see.

### disk (2024 day 9)

| | G | |
|---|---:|---|
| **natural** | 28.05 | |
| part 2's search: `free.toList \|> .filterMap … \|> .minBy .start \|> .filter …`, once per file | −4.08 | intermediate lists |
| part 1: a list of every block, then `filterMap`, `reverse`, `length`, a walk and a fold | −3.54 | intermediate lists, and lists where an array would do |
| part 1's checksum folds with a running pair `(sum, position)` | −1.46 | a pair rebuilt in a loop |
| part 2's layout as pairs of lists, `mapAccumLeft`, `sumBy` | −0.21 | |
| the digits read by `Std.Parse` (`many1 digit`) | −1.26 | the parser library |
| the rest | −0.04 | |
| **plain twin** | 17.46 | |
| Lean's port | 6.21 | |
| Lean with our search | 7.73 | |

The checksum's 1.46 was measured alone, from the natural program; part 1's
other 3.54 is the rest of the step that moves part 1 to arrays (5.00 together).
Done alone, without the search change first, that step saves 6.4, so the parts
overlap a little. `Map.alter` copying a set's path (SW-7480) is in both
programs, so it isn't in this gap.

### dijkstra (2021 day 15)

The base is the day's program with std's `Graph.distances` and Aoc.Common's
grid code copied in, proofs left out (`dij-m0.sw`).

| | G | |
|---|---:|---|
| **natural** | 9.40 | |
| the grid read by `Std.Parse`, the list of all vertices the proofs need, grid conversions (not split) | −0.81 | the parser library, and others |
| the result: a `Map` of all 260,000 costs is built, and one is read | −1.00 | work the caller doesn't use |
| the cost table and numbering reached through records of functions | −0.49 | closures and dictionaries at run time |
| each vertex's edges: a list of neighbours, filtered into a list of pairs, then walked | −0.87 | intermediate lists |
| the queue holds `(cost, Position)` pairs, not numbers | −0.68 | pairs and records as keys |
| two arrays of `Option Nat` (best so far, settled), not one array of numbers | −1.06 | boxed values in an array; work done twice |
| `Position` records, the levels behind a function | −0.09 | |
| **plain twin** | 4.40 | |
| Lean's port | 1.45 | |

### expressions and scan (2020 day 18, 2024 day 3)

Not split further here; the twins are SW-7241's and SW-7371's.

| | expressions | scan |
|---|---:|---:|
| **natural** | 29.86 | 15.35 |
| effect handlers, removed by hand | −4.20 | −3.11 |
| combinators copied for their known functions | −0.28 | −2.06 |
| the library's own data: words turned to character lists on every try, notes of failures, the lists `many` builds | −15.89 | −6.79 |
| **plain twin** | 9.49 | 3.39 |
| Lean's port | 6.58 | 6.57 |

What the last row is made of is in
[SW-7371-stage5-twin.md](../reviews/SW-7371-stage5-twin.md) [from that review].

### By cause, over disk, dijkstra and memory-game

The three gaps total 20.4 G.

| Cause | G | Share |
|---|---:|---:|
| records and pairs rebuilt in a loop, or taken apart in a helper | 6.9 | 34% |
| intermediate lists | 8.5 | 42% |
| work the library does that the caller doesn't need (the result `Map`, a second table, boxed options) | 2.1 | 10% |
| the parser library, grid conversions | 2.1 | 10% |
| closures and dictionaries at run time | 0.5 | 2% |
| the rest | 0.3 | 2% |
| a tree where an index would do; persistent copies | 0 | |

## 3. The remedies, and what others do

**Records and pairs rebuilt in a loop.**

- *What others do.* GHC's worker/wrapper transformation, after demand
  analysis, passes a record's fields in place of the record, and its "CPR"
  analysis does the same for a function's result
  ([GHC user guide](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/using-optimisation.html),
  `-fworker-wrapper`, `-fcpr-anal`). Koka and Lean reuse the dead cell for the
  new one
  ([Koka book §2.5](https://koka-lang.github.io/koka/doc/book.html)); neither
  is documented as unpacking it, and Lean's 1.60 times above says it doesn't.
- *For us.* A pass in the shared optimiser: when a loop takes a
  one-constructor value apart on entry and builds a new one for the next turn,
  pass the fields. Leaner-native-code's stage 4 is this; its cost was
  "unknown".
- *Proofs.* None touched: it works on erased code and gives the same results.
  The machine and native code share the optimiser, so they still agree.

**Intermediate lists.** Three ways:

| | Rules with proofs | Stream-style definitions | The optimiser alone |
|---|---|---|---|
| What | a theorem `consumer (producer xs) = fused xs`, marked; the compiler rewrites run code by it | `map`, `filter` and the rest defined over a stepper, so inlining joins them | the optimiser knows std's list functions and joins adjacent ones |
| Who does it | Lean's `@[csimp]` is the nearest: a proved `f = g` makes compiled code use `g` ([source](https://github.com/leanprover/lean4/blob/master/src/Lean/Compiler/CSimpAttr.lean)). GHC's `RULES` are the same idea unproved: "GHC makes absolutely no attempt to verify" them ([user guide](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/rewrite_rules.html)) | Haskell's `vector`; Lean's and Roc's iterators, which users must ask for | GHC's foldr/build, by unproved rules in its library |
| Known weakness | one rule per pair, unless consumers share a form | "all stream combinators must be inlined and subsequently specialised"; about 5% of the paper's test programs kept leftovers ([paper](https://www.cs.tufts.edu/~nr/cs257/archive/duncan-coutts/stream-fusion.pdf)). Lean's own docs: removal "is not guaranteed" ([reference](https://lean-lang.org/doc/reference/latest/Iterators/Run-Time-Considerations/)) | silent: nothing says a pipeline failed to join |
| Proofs | untouched: definitions stay, and each rule is itself a lemma users want (`List.sumByMap` exists already) | every lemma that unfolds `List.map` breaks, or users learn a second type | untouched, but the optimiser is trusted more |
| Trust added | none: the kernel checks each rule | none | the optimiser's knowledge of std |

*Withdrawn (SW-7487, §3a): rules reach 28% of sites.* I recommended rules with
proofs: the option only a prover can have, and it
adds no trust. To keep the rule count down, state consumers as `foldLeft` and
give each producer one rule into `foldLeft` (`map`, `filter`, `filterMap`,
`withIndex`, a map's or set's `toList`, a range, `replicate`): that is one
rule a producer, not one a pair. Two limits:

- Rules hold for pure functions. Fusing `map f` with `filter p` runs `f` and
  `p` turn about, so with effects the order would change; those calls stay as
  written.
- Time bounds (`f.time`) are derived from the definitions. Fused code does no
  more work, so a proved bound stays an upper bound.

attributes.md already lists "proof-backed implementation replacement (Lean's
`csimp` style)" as fitting the attribute contract; nothing of it is built.
SW-2460 (`withIndex |> sumBy` allocates a pair an element, why disk was once
rewritten) would close with it.

**Closures and dictionaries.** Lean's `@[specialize]` copies a function for
its function and instance arguments
([source](https://github.com/leanprover/lean4/blob/master/src/Lean/Compiler/Specialize.lean));
GHC's `SPECIALIZE` and `INLINABLE` do it for dictionaries; Roc makes every
call direct
([design note](https://github.com/roc-lang/roc/blob/main/design/lambda-set-specialization.md)).
We have this (SW-2135, SW-6662, SW-7421), and what is left is 5% of one
program. SW-2408 (only bodies of size 24 or less are inlined) is the open end.
No new stage.

**Other representations behind the same interface.**

- *Hash maps.* Lean has `Std.HashMap`, Roc's `Dict` is a hash table
  ([Lean](https://github.com/leanprover/lean4/blob/master/src/Std/Data/HashMap/Basic.lean),
  [Roc](https://github.com/roc-lang/roc/blob/main/docs/langref/dictionaries-and-sets.md)).
  None of the five programs loses time to a tree where Lean's port hashes or
  indexes: disk's free space is a tree map in Lean too. D2595 (no `NatMap`;
  make `Map` faster) stands; I found no evidence against it. `aoc/` declares
  56 maps or sets keyed by a position or a number, so the question is worth
  asking again with a program where the lookups dominate.
- *Flat arrays of small values.* An `Array (Option Nat)` holds a pointer to a
  cell for every `Some`. Part of dijkstra's 1.06 G. This is
  [compact-values.md](compact-values.md)'s subject, not restaged here.

**In-place updates of values held in containers.** Lean has the same trap: its
`Array.modify` first swaps the element out so it stays unshared
([source](https://github.com/leanprover/lean4/blob/master/src/Init/Data/Array/Basic.lean)).
Roc and Koka update in place when the count is 1
([Roc](https://github.com/roc-lang/roc/blob/main/docs/langref/expressions.md)).
Ours is SW-7480 (`Map.alter`), 3% of disk once freeing is cheap [from the
study], in the natural program and the twin alike. Keep the ticket; no stage.

Not verified: whether Koka or Roc fuse list functions (their documentation
doesn't mention it), and whether Roc's `List.update` keeps the element
unshared.

## 3a. Intermediate lists again, after the count of sites (SW-7487)

**What a list costs** [measured, `list-cost.sh`: a million numbers, 20 times,
instructions an element]:

| | fused | with the list | the list costs |
|---|---:|---:|---:|
| `xs.map step \|> .sum` against `xs.sumBy step` | 131 | 275 | 144 |
| two maps, then `sum` | 172 | 440 | 134 each |
| `xs.filter isEven \|> .sum` (half kept) | 178 | 253 | 150 a kept element |
| the program's own recursion over `xs.map step` | 132 | 275 | 142 |
| the same on a list nobody else holds (cells reused) | 268 | 395 | 127 |
| `table.toList` folded, against `table.foldLeft` | 183 | 459 | 276 an entry |
| *walking a list and adding, for scale* | *93* | | |

- A cell made, read and freed is about 140 instructions, half as much again
  as the plainest loop over a list. Lean's lists cost it less in the same
  proportion as everything else: its disk pays 1.5 G for the search's lists
  where we pay 4.1 G, 2.7 times, and the plain twins differ by 2.8 [measured,
  §2].
- disk's search is 9,000 instructions a file over the fold, for a map of at
  most nine entries. The list cells are about half of that by the table
  above [estimated]; the rest is an `Option` and a `Span` made for every
  entry where the fold makes one for a better entry only.

**The mechanisms, and what each would reach.** Shares are ceilings from
SW-7487's sites file: a site counts if nothing rules it out.

| | all 416 | in loops, 226 | `aoc/` | `tools/fmt` |
|---|---:|---:|---:|---:|
| a dozen proved rules | 28% | 23% | 36% | 8% |
| every pair of std functions joined (std in a build-and-fold style, or an optimiser that knows std) | 57% | 54% | 68% | 24% |
| and the program's own walkers copied for their producer | 70% | 69% | 78% | 47% |
| cells reused, not removed | does not apply: reuse already happens, and saves 17 of 144 | | | |

Out of every mechanism's reach: `reverse`, `sort` or `unique` as the
producer (about 66 sites, 41 of them the formatter's `trailsBack words.reverse`),
a consumer that needs the whole list (28), a list used twice (13), effects
(13).

- **Std in a build-and-fold style, joined by inlining.** GHC's way: its
  library's list functions are "good producers" and "good consumers" joined
  by rewrite rules
  ([user guide](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/rewrite_rules.html)).
  The original paper's limits: `zip` fuses with one argument only, and
  irregular consumers "really need full scale deforestation"
  ([paper, §9](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/deforestation-short-cut.pdf)).
  It works only on the library's own functions, so it stops at 57%. For us it
  also means either redefining `List.map` and the rest, which breaks every
  lemma that unfolds them, or a second definition of each proved equal to
  the first. Not recommended.
- **The optimiser copying a walker for its producer.** Our specialiser
  already copies a function for a known function, dictionary or constant
  argument (SW-2135, SW-6662, SW-7421). This adds one more kind of known
  argument, a call of `map`, `filter`, `filterMap`, a range, `withIndex`,
  `take`, `drop` or `++`: in the copy, the match on the list becomes a step
  of the producer. `sum`, `any` and `find` are walkers like any other, so
  an early exit keeps working, and no rule per pair is needed. A map's or
  set's `toList` (56 sites, disk's search among them) is harder: the
  producer walks a tree, so only walkers that pass their state forward fit.
- **What is known of this family.**
  - Wadler's deforestation joins any composition of functions in "treeless
    form", first-order and using each variable once; it "does not apply to
    terms that traverse a data structure twice"
    ([paper](https://homepages.inf.ed.ac.uk/wadler/papers/deforest/deforest.ps)).
    GHC's manual lists no such general pass.
  - GHC's call-pattern specialisation "specializes recursive functions
    according to their argument 'shapes'"
    ([user guide](https://downloads.haskell.org/ghc/latest/docs/users_guide/using-optimisation.html)).
    Its paper reports 10% on average and warns that "failure to fuse can
    turn a good program into a bad one"
    ([paper](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/spec-constr.pdf)).
    Neither source says it removes a list between a library function and a
    program's own recursion.
  - Supercompilation does remove such lists, and is not something to copy:
    one report has a "harmonic mean reduction of 70%" of run time but "it
    might take very long indeed" to finish, and one program allocated
    18,000 times more
    ([paper](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/supercomp-by-eval.pdf)).
    Whether it ever shipped in GHC: not verified.
  - Koka and Lean take the other road, reuse: on a list nobody else holds,
    `map` "does not allocate any memory"
    ([Lean's paper, §2](https://arxiv.org/pdf/1908.05647)), "effectively
    updating the list in-place"
    ([Koka's, §2.4](https://www.microsoft.com/en-us/research/wp-content/uploads/2020/11/perceus-tr-v4.pdf)).
    We do the same already.
  So the narrow form, one known producer into one walker, is established;
  the general form is known to be fragile or explosive.

**What it would save** [measured by hand in §2, as before]: disk 15% (needs
the `toList` case) and perhaps 4% more in part 1; dijkstra 9%. These are the
same figures stage B claimed; only the route differs.

**Run again on 23 December (SW-7491), in cycles: still don't build it.** The test
below was met on disk (its search without lists: 9.6% fewer cycles, 13.4% fewer
instructions), and a list costs 21.8 cycles and 138 instructions an element (an entry
of a map's `toList` 60 and 291). But the pass can't have disk's gain: a walker copied
for a map's `toList` keeps a stack that costs as much as the list (+2.4%). dijkstra's
lists removed alone give +0.2 to +4.6%, not -9%: that figure came with its four
directions written out. A copy pays only where the producer's function doesn't return
a cell from a call, which leaves at most 29% of the loop sites, under the third asked
for here. Figures, the bound and what would pay instead:
[walker-copies.md](walker-copies.md).

**Recommendation: don't build it now.**

- The cost of a cell is mostly compiled-code cost, which the stages of
  leaner-native-code attack for every program, not only at pipelines.
- The gain is concentrated. Two chains make all of disk's and dijkstra's
  figures. 190 of the 416 sites run once, many over a few dozen items.
- **The test afterwards:** when leaner-native-code's stage 2 is in, run
  `list-cost.sh` and the disk ladder again. If a list still costs over 80
  instructions an element and disk's search step is still over 10%, prototype
  the walker copy for `map`, `filter` and ranges only (1 Opus lane
  [estimated]), with a dump of the sites it fuses. Stop if it fuses under a
  third of SW-7487's 226 loop sites.
- Until then the cheap remedies are local: `Map.foldLeft` where a map is
  searched in a loop, and SW-7487's `trailsAtEnd` for the formatter's 41
  sites.

## 4. The plan

Gains are instructions on the ordinary build, against today.

| Stage | Gain | Cost | Stop line | Cheapest disproof |
|---|---|---|---|---|
| **A. A loop's record carried as its fields** | memory-game −30 to −37% [ceiling measured: the twin]; disk −5% [measured by hand]; others unknown | 1 to 2 Opus lanes [estimated] | memory-game under 20% | Count, in the optimised code of every `aoc/` day's `main`, the loops that build a cell of the type they take apart. Under one day in six: build it only if cheap. A script over `STITCHWORT_DUMP_IR`, an hour. |
| **B. Intermediate lists removed** (was "fusion by proved rules"; withdrawn, §3a) | disk −15%, dijkstra −9% [measured by hand], by a walker copied for its producer | 1 Opus lane for a prototype [estimated] | under a third of the 226 loop sites fused | Not now. After leaner-native-code's stage 2, `list-cost.sh` again: build only if a list still costs over 80 instructions an element and disk's search is still over 10%. |
| **C. `Graph.distances` does less** | dijkstra −11% (one table of numbers) and up to −11% (a cheaper result) [measured by hand] | the one-table search redoes proofs in Graph/Search.sw, 1 to 2 Opus lanes; a cheaper `toMap`, 1 Sonnet lane [estimated] | the table under 8% | done: `dij-m5.sw`, `dij-m1.sw`, `tomap.sw` |
| **D. The parser library's data** (under way) | expressions up to −53%, scan up to −44% [ceilings measured: the twins] | handler-removal.md's stage 5 and D4136 | theirs | a ladder like §2's from the specialised twin to the plain one, to rank words, notes and `many`'s lists: one probe lane |

**Order: A; D carries on beside; C last; B waits for the test in §3a** (it
was "A, then B's disproof": the disproof ran as SW-7487 and B failed it). A needs no
decision and nothing from users. Its stop line in leaner-native-code was three
programs at 5%; two are measured here (37% and 5%).

C is the weakest. Only two AoC programs call `Graph.distances` (2021 day 15,
which is the benchmark, and 2024 day 16, which uses every cost), so a second
entry point for one target would be tuned to the benchmark, and I don't
propose one. What is general in C: `List.toMap` on 250,000 pairs already in
order takes 1,800 instructions a pair [measured, `tomap.sw`], and 14 places
in the three trees' program code build a map from a list.

### Stage A's count (SW-7484, 22 December 2026)

**It passes its stop line, narrowly, and the gain outside two benchmarks looks
small.** The line was: found in under one AoC day in six, and under 5% in every
benchmark but memory-game. Found in 15 of 89 days (one in six is 14.8), and disk
is at 5.2%.

Counted on the optimised code of every day's `main`, `games/rogue` and
`tools/fmt`, by a throwaway pass (commit marked WIP on `lane/SW-7484`). A loop
counts if it takes a parameter of a one-constructor type apart and gets a freshly
built one in a call to itself or round its group. Handlers' and `Partial` loops
that recur through function values aren't seen.

| Day | Loop | Value | Built each turn | Also used whole | Share of the run |
|---|---|---|---|---|---|
| 2020-15 | `Nat.iterate` | `Game`, 3 fields | always | helper `nextAfter` | 36% [measured by hand] |
| 2024-09 | `List.foldLeft` | pair | always | | 5.2% [measured by hand] |
| 2021-17 | `hitsWithin` | `Probe` of two `Coords` | always | helper `past` | 7 to 21% [estimated] |
| 2020-14, twice | `List.foldLeft` | `Computer` | on some branches | passed to a function value | at most 26% |
| 2018-06 | `List.foldLeft` | pair | only when one as near or nearer is found | | at most 7% |
| 2025-06, twice | `List.foldLeft` | pair | always | | under 5% |
| 2026-09, twice | `List.foldLeft` | pair, `Agenda` | on some branches | | under 2% |
| 2026-07, twice | `List.foldLeft` | pair, `Agenda` | on some branches | | under 1% |
| 2020-12 | `Nat.iterate` | `Coords` | always | | under 1% |
| 2021-06, 2026-06, 2026-10 | | `Counts` (9 fields), `Coords`, `NonEmptyList` | always | | about 0 |
| 2020-11, 2021-11 | `settle`, `cascade` | `Grid` | by a helper | stored, passed on | about 0 |
| 2024-15, twice | `foldLeft`, `firstFree` | `Warehouse`, `Offset` | some, or by a helper | captured, stored | not run: no input here |

"Under" and "at most" are upper bounds: every call of that std function in the run [measured,
the machine's profile] times memory-game's 132 instructions a turn, over the
native run's instructions [measured]. 2021-17's range is one to three cells a turn.

- **In every path, or only some:** "always" and "on some branches" above. Most
  also return the value whole when the loop ends.
- **Loops that only hand the record to a helper**, which takes it apart, are not in
  the table. They add two days (2020-08, 2024-06), both under 1%.
- **Benchmarks, all fifteen:** memory-game and disk as above; octopus and pidigits
  have such loops at under 0.1% [estimated from turns]; the other eleven have none.
- **games/rogue:** one (`actAll`), which stores the record. **tools/fmt:** 46
  parameters, 36 of them `Fmt.Around` (5 fields), all handed on whole, most of
  them round a group of 83 functions. How hot they are wasn't measured.
- **Lists, options and trees** taken apart and rebuilt (`List.last`,
  `List.append`, a fold into a map) are in every day and are not this pass's: a
  value with several constructors has no one set of fields to carry.

The design is [loop-records.md](loop-records.md). **Built** (SW-7484, 23 December
2026): memory-game −39% and disk −5% on the ordinary build, nothing else measured
worse by more than 0.7%. 2021-17's estimate above was wrong: it gains 0.5%.

**Who gains among ordinary programs** (a search of program files, proofs and
tests left out; `count.sh`; rough, and `tools/fmt` mixes code and proofs):

| | `aoc/` | `tools/fmt` | `games/rogue` |
|---|---:|---:|---:|
| a list step feeding another (B) | 169 | 85 | 3 |
| a map or set turned into a list (B) | 162 | 23 | 3 |
| folds whose running value is a pair or record (A) | 8 | 0 | 0 |
| loops over a function value (A, in part) | 74 | 6 | 0 |
| graph searches of any kind | 8 files | 0 | 0 |
| a map built from a list (C) | 14 in all three | | |
| parser combinator calls (D) | 258 | 4,096 | 0 |

- B: 134 files have at least one pipeline. The commonest pairs are a `toList`
  into `map`, `map` into `map`, and `reverse` into `length`; 54 distinct pairs
  on one line, the top 12 covering 62% of 136.
- A: the search undercounts badly. A loop that rebuilds a record is usually a
  recursive function with a record parameter, which a text search can't tell
  from any other. Hence A's disproof on the compiled code.
- D reaches everything: every AoC day parses, and the formatter is a parser.

**Not tuned to the benchmark.** A is a general pass, and D is the
library every program parses with. C is the exception, as said above.

## 5. What stays slower than Lean

- **Nothing about natural code itself.** Lean has no advantage there to keep.
  With A we would do better on records in loops than Lean does; on lists we
  would stay level with it in proportion (§3a).
- **The compiled code under every program.** The plain twins run 2.8 (disk),
  3.0 (dijkstra) and 3.9 (memory-game) times Lean's instructions today
  [measured]. Leaner-native-code's stages and clang bring their cycles to 1.1
  to 1.5 times Lean [from the study]. That is where D4150's "about 1.9 times
  on the core ten" comes from.
- **Wide values.** 24 bytes a value and a 16-byte header: 1.06 to 1.19 times
  today, 1.11 to 1.49 in tight code [from the study]. memory-game peaks at
  690 MB against Lean's 233 [measured].
- **Limits checked on every call:** 1.0 to 1.3 times in tight code [from the
  study]. A choice, kept for clean errors.
- **Library code shaped by its proofs.** `Graph.distances` keeps a settled
  table because its proof wants one. C removes that case; there will be
  others, each found by a ladder like these.
- **Lists.** A program that builds a list of every block does more than one
  that fills an array, in any language. Fusion removes lists that are only
  passed along, not lists the program keeps. About 2.5 G of disk's part 1 is
  this [estimated].

## 6. What I didn't check

- No stage is built. The "after" columns assume a pass does what my hand
  edits did.
- Cycles and wall time: none measured; the machine was busy.
- dijkstra's first 0.81 G isn't split, and the mirror `dij-m0.sw` is 9% below
  the real program, so its rows are good to about that.
- Lean written our way: two programs, one change each. Not dijkstra.
- Whether A helps dijkstra, expressions or scan.
- The clang build. The shares should hold; the totals are lower.
- octopus, bridge, matcher and the wide five.

## 7. Questions for Matt

- **D4152 is withdrawn** (22 December, SW-7487): rules reach 28% of sites,
  under the half this note set as its line. Nothing replaces it: §3a's pass
  needs no language feature.
- **D4153: judge natural code against our own plain twin, with a target of
  1.2 times?** [rec: yes]
  - The problem: "times Lean" mixes two things. Lean's ports are plain code,
    and Lean written our way is 1.2 to 1.6 times slower than they are.
  - The change: each benchmark program with a twin reports natural over plain
    (today 1.59, 1.61, 2.14, and 3.1 and 4.5 for the parsers), beside plain
    over Lean, which is D4150's.
  - What it should do: library and optimiser work gets its own number, which
    compiled-code work can't move.

The orchestrator's calls, not questions: stage A (an optimisation with results
unchanged, D3447), and the probe lane for D's ladder.

**Small tickets worth filing**

- `Graph.distances`' cost table: one array of numbers in place of two of
  `Option Nat` (stage C).
- `List.toMap` on a list already in key order: 1,800 instructions a pair.
- Add natural-style Lean twins to `bench/compare` for memory-game and disk
  (`SW-7482-probes/lean`), if D4153 is yes.
- A copied compiler can't build once `main` is rebuilt: it looks for its
  runtime library in `main`'s `target/`. `STITCHWORT_RUNTIME` fixes it, but is
  documented for tests only.
