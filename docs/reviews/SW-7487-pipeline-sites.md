# Would a dozen fusion rules reach half of the pipeline sites? (SW-7487)

22 December 2026, Sonnet 5.6. Paper study: code read, nothing built or run.
It is the cheapest disproof of stage B in
[natural-code-fast.md](../proposals/natural-code-fast.md). The sites are in
[SW-7487-sites.tsv](SW-7487-sites.tsv).

## Verdict

**No: a dozen rules do not reach half. The best dozen remove every
intermediate list at 118 of 416 sites (28%), and 154 of 541 lists (28%).**
That is a generous count. Counting only sites in loops, it is at most 65 of
226 (29%). Stage B's own test ("under half, rules don't scale") is failed.

| | sites | lists removed | sites wholly fused | share of sites |
|---|---:|---:|---:|---:|
| all | 416 | 154 of 541 | 118 | 28% |
| sites in loops (the best dozen for loops) | 226 | 88 of 280 | 65 | 29% |
| `aoc/` (its own best dozen) | 292 | 137 of 385 | 107 | 37% |
| `tools/fmt` (the listed dozen) | 114 | 11 of 144 | 9 | 8% |
| `games/rogue` (the listed dozen) | 10 | 4 of 12 | 3 | 30% |

Why more rules don't rescue it:

- 126 of the 416 sites are out of reach of any list rule: the consumer is the
  program's own function (100), the list is used twice (13), or a function in
  the chain has effects (13). That leaves 290 (70%) at best.
- With a rule for every producer and for every pair that occurs at least
  twice, the total is 229 sites (55%). With 40 rules it is 199 (48%).
- The pairs are spread thin: the commonest library-to-library pair
  (`map` into `++`, `toList` into `map`, `range` into `map`) occurs 12 times.

## What counts as a site

A site is one chain: a list made by a library call (or a map, set, array or
text turned into a list) and used directly by another call, through dots,
pipes, nesting or a `let` used once. A chain `a |> .filter p |> .map f |>
.sum` is one site with two intermediate lists. I counted all sites; there is
no sampling. Left out: proofs, specs, tests, theorem statements, macros;
the parser library's own lists (`many`, `sepBy`) and their `.toList`
conversions; `Option.map` and `Result.map`; accumulators that are reversed
and returned; `[..a, ..b]` literals as consumers.

I kept, and marked, three kinds that no rule reaches: the program's own
function as consumer, a list used twice, and effects.

"In a loop" and "pure" are my reading of the code, not a measurement. Many
"once" sites run over a few dozen items, where fusion would gain nothing.

The counts rest on a hand reading of the lines a text search flagged in code
reachable from a `main` by name. Treat them as good to about 10%. Forty more
sites, all of them covered, would still only give 35%.

## Producer against consumer

Intermediate lists (541), by what makes them and what uses them.

| producer | own fn | map | filter, filterMap | flatMap | `++` | fold-like | search | set, map, bag | sort, unique, reverse | drop, take | used twice | other | total |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| map | 14 | 2 | 3 | 2 | 12 | 11 | 2 | 8 | 7 | | 6 | 39 | 106 |
| reverse | 39 | | | | 6 | | | | | 12 | 1 | 11 | 69 |
| toList | 8 | 12 | 4 | 8 | | 5 | 5 | 2 | 1 | 1 | | 10 | 56 |
| range | | 12 | 3 | 4 | | 6 | 5 | 1 | | | | 2 | 33 |
| filter | 3 | 7 | | 3 | | 12 | | 1 | | | 1 | 4 | 31 |
| flatMap | 3 | | 2 | | 1 | 2 | 1 | 11 | 7 | | | 4 | 31 |
| withIndex | | 4 | 2 | 6 | | 2 | 11 | | 1 | | | 3 | 29 |
| drop | 9 | 1 | | | 2 | | 8 | | | | | 9 | 29 |
| filterMap | 3 | | 1 | | 4 | 4 | | 4 | | | 1 | 2 | 19 |
| take | 6 | 4 | | | 1 | 3 | | 1 | | | | 1 | 16 |
| `++` | 2 | | | | | 2 | 2 | | 8 | | 1 | 1 | 16 |
| sort | 2 | | | | 1 | 1 | | | | 1 | 1 | 8 | 14 |
| lines | 6 | 4 | 2 | | | | | | | | | | 12 |
| other | 5 | 24 | 2 | | 5 | 20 | 2 | | 4 | 2 | 2 | 14 | 80 |
| **total** | 100 | 70 | 19 | 23 | 32 | 68 | 36 | 28 | 28 | 16 | 13 | 108 | 541 |

## The best dozen

Chosen by search to wholly fuse the most sites. Running totals are over all
416 sites and 541 lists.

The count assumes **any consumer that is a fold underneath costs no rule**:
`foldLeft`, `sum`, `sumBy`, `count` (which std defines as folds), and also
`length`, `minimum`, `maximum`, `any`, `all`, `find`, `findMap`, `toSet`,
`toBag`, `toMap`, `fromDigits` and the like. In the source most of these are
not written as folds, so each needs its own rewrite or an optimiser that
sees through it. If each costs one of the dozen, the result falls to **69
sites (17%), 86 lists**.

| # | Rule | std proves it? | sites | lists |
|--:|---|---|--:|--:|
| 1 | `(xs.map f).foldLeft z g = xs.foldLeft z (acc x => g acc (f x))` | yes, `List.foldLeftMap` | 20 | 30 |
| 2 | `m.toList.foldLeft z g = m.foldLeft z g'` | partly: `Map`, `Array`, `Vec` (`foldLeftToList`); none for `Set` or `Text` | 33 | 43 |
| 3 | `(a ..< b).foldLeft z g = Nat.foldRange a b z g` | no (and no such fold) | 45 | 55 |
| 4 | `(a ..< b).map f = Nat.mapRange a b f` | no | 57 | 67 |
| 5 | `(xs.filter p).foldLeft z g = xs.foldLeft z (acc x => if p x then g acc x else acc)` | no (special cases `sumByFilter`, `countFilter`) | 68 | 81 |
| 6 | `xs.withIndex.foldLeft z g = (xs.foldLeft (0, z) step).snd` | no | 77 | 94 |
| 7 | `(xs.flatMap f).foldLeft z g = xs.foldLeft z (acc x => (f x).foldLeft acc g)` | no (special cases `sumByFlatMap`, `anyFlatMap`) | 85 | 108 |
| 8 | `xs.map f ++ ys = xs.mapOnto f ys` | no (`mapAppend` is a different equation) | 92 | 120 |
| 9 | `m.toList.map f = m.collect f` | no | 99 | 131 |
| 10 | `(xs.filterMap f).foldLeft z g = xs.foldLeft z (acc x => (f x).fold acc (g acc))` | no | 106 | 140 |
| 11 | `m.toList.flatMap f = m.collectMany f` | no | 113 | 148 |
| 12 | `(xs.flatMap f).unique = xs.uniqueBind f` | no | 118 | 154 |

Names on the right-hand sides (`foldRange`, `mapOnto`, `collect`,
`uniqueBind`) are placeholders for functions that would have to be written.

- **std proves one of the twelve outright** (rule 1) and part of a second.
- Rules 2, 9 and 11 are one rule for each type that has a `toList`, so "a
  dozen" is nearer twenty equations.
- Rule 6 turns a list of pairs into a running pair, which only pays once
  stage A (records carried as fields) is in.
- A search after a fused producer must still stop early, or `range |> find`
  gets slower. A plain `foldLeft` form doesn't.

**The equations std has today** (`mapMap`, `foldLeftMap`, `sumByMap`,
`sumByFilter`, `filterFlatMap`, `minimumOfMap`, `maximumOfMap`, `allAppend`,
`anyAppend` and others of that family) match 16 of the 541 lists and wholly
fuse 11 sites (3%). `filterMapMap`, `countMap`, `anyMap`, `sumByFlatMap`,
`sumByReverse` and `foldLeftZipWith` are there too, but no site, or almost
none, needs them as they stand.

## What the dozen miss, and why

298 sites are not wholly fused.

| Why | sites |
|---|--:|
| the program's own function consumes the list | 100 |
| a further pair rule would be needed | 119 |
| the consumer needs the whole list (sort, unique, reverse, group, split, parser choice, graph building) | 28 |
| the producer is sort, unique or reverse, so the list is built anyway | 25 |
| list used twice | 13 |
| effects in the chain (mostly `Fail` in a line-by-line parse) | 13 |

28 of these 298 are partly fused: some list goes, another stays.

- **Own functions** are the largest block. 41 are one idiom in the formatter,
  `trailsBack words.reverse`, where `trailsBack` is a short recursion; a
  `trailsAtEnd words` written once would remove them all with no rule.
  Without them the dozen reach 31%, not 28%.
- **Strings:** `joinWith` and `Text.concat` take a list of texts. Fusing
  into them by a fold would join in quadratic time, so they need their own
  builder.
- **Sorting and grouping** build their result whatever feeds them.
- **The formatter** is mostly hand-written recursion over its own trees,
  splicing lists: rules reach almost nothing there.

## What this means for stage B

The count is against rules as a general feature reaching ordinary code. It
says nothing against the measured gains: disk's `toList |> .filterMap |>
.minBy` needs three rules (`toList`, `filterMap`, and `minBy` as a fold),
and dijkstra's edge lists need their consumer stated as a fold, as the
proposal says. So the question for D4152 changes from "std
gets about a dozen rules and pipelines run as one loop" to "a few rules aimed
at hot loops, for perhaps a quarter of sites". Two other routes were not
measured here: an optimiser that joins adjacent std functions (it sees
through `minimum` or `toSet` with no rule each, but still stops at own
functions), and streams.

## Not checked

- No timing: how much any site costs, or whether its list is large.
- Pipelines split across functions (`grid.cells.count …`, where `cells` is
  `Aoc.Common`'s own `map`). A rewrite would see them only after inlining.
- A `let` used once but far from the line that made it may have been missed.
- List literals that splice library results (`[..xs.map f, last]`).
- `std` itself, `bench/`, and examples.
