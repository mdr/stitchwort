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
2. **Fusion by proved rules**: a theorem such as "the least of a filtered list
   is this fold" marked so the compiler may rewrite run code by it. disk
   spends 15% on the lists of one search; dijkstra 9% on lists of edges.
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

| Natural program over its plain twin, instructions | today | after 1 and 2 | and 3 |
|---|---:|---:|---:|
| memory-game | 1.59 | 1.0 | |
| disk | 1.61 | 1.2 to 1.3 | |
| dijkstra | 2.14 | 1.9 | 1.5 |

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

I recommend rules with proofs. It is the option only a prover can have, and it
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

## 4. The plan

Gains are instructions on the ordinary build, against today.

| Stage | Gain | Cost | Stop line | Cheapest disproof |
|---|---|---|---|---|
| **A. A loop's record carried as its fields** | memory-game −30 to −37% [ceiling measured: the twin]; disk −5% [measured by hand]; others unknown | 1 to 2 Opus lanes [estimated] | memory-game under 20% | Count, in the optimised code of every `aoc/` day's `main`, the loops that build a cell of the type they take apart. Under one day in six: build it only if cheap. A script over `STITCHWORT_DUMP_IR`, an hour. |
| **B. Fusion by proved rules** | disk −15% [measured: variant d1 is what the rules give]; dijkstra −9% [measured by hand, needs `relaxEdges` stated as a fold]; disk part 1 perhaps −4% more [estimated] | the attribute and rewrite, 2 Opus lanes; a dozen rules, 1 Sonnet lane [estimated] | disk under 10% | Classify the pipeline sites in `aoc/` and `tools/fmt` by producer and consumer. If a dozen producer rules and the fold form reach under half, rules don't scale. Half a day, on paper. |
| **C. `Graph.distances` does less** | dijkstra −11% (one table of numbers) and up to −11% (a cheaper result) [measured by hand] | the one-table search redoes proofs in Graph/Search.sw, 1 to 2 Opus lanes; a cheaper `toMap`, 1 Sonnet lane [estimated] | the table under 8% | done: `dij-m5.sw`, `dij-m1.sw`, `tomap.sw` |
| **D. The parser library's data** (under way) | expressions up to −53%, scan up to −44% [ceilings measured: the twins] | handler-removal.md's stage 5 and D4136 | theirs | a ladder like §2's from the specialised twin to the plain one, to rank words, notes and `many`'s lists: one probe lane |

**Order: A, then B's disproof; D carries on beside; C last.** A needs no
decision and nothing from users. Its stop line in leaner-native-code was three
programs at 5%; two are measured here (37% and 5%).

C is the weakest. Only two AoC programs call `Graph.distances` (2021 day 15,
which is the benchmark, and 2024 day 16, which uses every cost), so a second
entry point for one target would be tuned to the benchmark, and I don't
propose one. What is general in C: `List.toMap` on 250,000 pairs already in
order takes 1,800 instructions a pair [measured, `tomap.sw`], and 14 places
in the three trees' program code build a map from a list.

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

**Not tuned to the benchmark.** A and B are general passes, and D is the
library every program parses with. C is the exception, as said above.

## 5. What stays slower than Lean

- **Nothing about natural code itself.** Lean has no advantage there to keep.
  With A and B we would do better on this style than Lean does.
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

- **D4152: fusion by proved rules, as a language feature?** [rec: yes, once
  B's half-day classification passes]
  - The problem: a pipeline of list functions builds every list in between.
    That is 15% of disk and 9% of dijkstra, and `aoc/` has about 330 such
    places.
  - The change: an attribute on a theorem that says two expressions are equal,
    letting the compiler use the right side when it compiles the left. Std
    gets about a dozen; users may add their own. Definitions and existing
    proofs don't change, and the kernel checks every rule.
  - What it should do: pipelines over pure functions run as one loop. disk
    −15% [measured by hand].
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
