# Walkers copied for their producer (SW-7491)

23 December 2026, Opus. A design for removing the list in `xs.filter p |> .map f |>
.sum`, the mechanism [natural-code-fast.md](natural-code-fast.md) §3a chose.
Nothing is built. **[measured]** is cycles on Speedwell, the ordinary build;
[probes](../reviews/SW-7491-probes/README.md).

## 1. My recommendation: don't build it

**The measurement passed its line, and the design then took the gain away.**

- **The line was met on disk.** Its search with no lists takes 9.6% fewer cycles
  (the line was 5%), and a list still costs 21.8 cycles and 138 instructions an
  element (lines: 20 and 80) [measured].
- **But this pass can't get disk's 9.6%.** Its list comes from a map. A walker takes
  one element and goes on later, so the copy has to keep a stack of the subtrees
  still to walk, and the stack's cells cost what the list's did: +2.4% [measured by
  hand]. The gain needs `minBy` to be one plain fold: the map can then drive it.
- **dijkstra gains nothing.** With only the lists gone and the loop kept in one
  function: +0.2%; as two functions, +4.3%. The 11% SW-7482 measured for this step
  came with the four directions written out, which is another change.
- **Two of the three busiest days I ran with sites it does reach:** 2020 day 17, 0%;
  2021 day 12, -4.3% [measured by hand, `days.patch`]. The second is `List.concat
  (xs.map f)`, which `flatMap` already says. The third, 2020 day 20, I didn't try.
- **It reaches 66 of the 226 loop sites (29%)** under the bound in §3 [counted by
  reading]. §3a's stop line was a third.

## 2. The change

    total (xs.map f) 0          total: | [], sum => sum | [y, ..rest], sum => total rest (sum + y)
    totalMap xs f 0             totalMap: | [], sum => sum | [x, ..rest], sum => totalMap rest (sum + f x)

The specialiser already copies a function for a known argument (`Simp::specialise` in
`crates/rt/src/opt.rs`). The new known argument is a call of a listed producer whose
result is used once. In the copy, the parameter becomes the producer's own state, the
match on the list becomes one step of the producer, and a recursive call on the tail
becomes a call of the copy.

- **Producers:** `map`, `filter`, a range, `withIndex`, `take` and `takeWhile`, `++`;
  `drop` is seen through, but makes no list itself. `filterMap` only where its
  function's `Some` and `None` are seen in the code.
- **Walkers:** any function, the program's own included, that matches the parameter
  once a turn and uses the tail only as that same argument of its own call.

## 3. When joining doesn't pay

By hand, nine loop shapes at twelve widths [measured], cycles saved an element:

| The joined loop | saves |
|---|---:|
| `map`, or `filter`, or `filterMap` with its function written in place, at up to 12 parameters | 10 to 28 |
| the same where the producer's function, or the consumer's, stays a call that returns a number or a `Bool` | 12 to 32 |
| **the producer's function stays a call that returns a cell, and the loop takes it apart** (`Option`) | **-2 to -24**, worse with each value carried |
| the same with a pair; or as two functions | -2 to +13 |
| the last two at 6 values carried and 4 captured: a helper of 13 parameters | **-62, -66** |

Width alone isn't the trouble: a one-function loop of 12 parameters still saves 20 to
27. Nor are captured values: each is carried once either way. Clang has the same
signs (`map` 16 to 20, `filter` 0 to 13, `opt` -5 to -22), so this isn't one back end's register
allocation. Why the returned cell costs more in the joined loop I didn't find out.

**The bound, counted on the copy after it is simplified.** Keep the copy only if:

1. it is one function: no helper takes part in the recursion;
2. it has at most 12 parameters, the widest measured;
3. it has no match on the result of a call that came from the producer.

Otherwise drop the copy and leave the call as it was. dijkstra's edges fail 3 (its
`step` stays a call that returns an `Option`), and rightly.

**What is left of the 416 sites** ([`reach.py`](../reviews/SW-7491-probes/reach.py)):

| Producers known | sites | in loops, of 226 |
|---|---:|---:|
| `map`, `filter` | 61 (15%) | 35 (15%) |
| and ranges | 89 (21%) | 49 (22%) |
| and `withIndex` | 104 (25%) | 53 (23%) |
| and `take`, `takeWhile`, `drop` | 118 (28%) | 63 (28%) |
| **and `++`: the set above** | **121 (29%)** | **66 (29%)** |
| and `filterMap`, if every function is seen through | 136 (33%) | 76 (34%) |

`aoc/` has 94 of the 121, the formatter 21, the roguelike 6. These are ceilings: rules
2 and 3 depend on each site's functions, which I didn't check. §3a's 70% also counted
every other producer, maps and sets among them (52 sites), `flatMap`, `drop` alone,
and consumers that read the list twice or whole (`toMap`, `joinWith`, `toArray`).

## 4. What stays the same

- **Order and failure.** Only pure functions, so order can't be seen. Chains with
  effects (13 sites) are refused. A function that can fail has an effect.
- **Stopping early.** `find` on a joined `map` calls `f` on fewer elements. That
  changes no result. If `f` doesn't end within its limits on a later element, the
  run now succeeds where it was stopped: D3447 allows getting further. `Partial`
  functions are refused.
- **Steps and frames.** One loop's frames in place of two, so fewer steps. The depth
  is the walker's; `map`'s own is already constant (`trmc`). One case to refuse: a
  walker that isn't a tail call with a skipping producer (`filter`) must skip in a
  tail call, or its depth rises from the elements kept to the elements walked. A run
  stopped at a limit gives the same message, later; the function named may be the copy.
- **Allocations** never rise: each list cell goes, and nothing is stored in its place.
  That is why producers that need a stack (a map, a set, `flatMap` over a tree) are out.
  Peak memory should fall with the list; a captured value now lives as long as the loop.
- **Growth.** The specialiser's limits: 200 nodes a function, 64 copies of one, the
  program's own size in all. A chain of n producers makes n copies at most.
- **The passes around it.** In the specialiser, so before loop records
  ([loop-records.md](loop-records.md), in review), which then sees one loop where
  there were two; the producer's state isn't a record. A failed copy must be dropped
  before its size is charged.

## 5. The cheapest disproof

**Done, by hand, and it disproves enough** (§1). What it leaves is a day like 2021
day 12. If the question comes back, the next cheapest is a count, not a pass: a build
with `call-counts` over `aoc/`, elements walked at the 66 loop sites times 20 cycles,
over each day's cycles. Build only if three days come to 5%; about an hour. The
prototype after it is one producer, `map`, with the three rules: one Opus lane
[estimated].

## 6. What would pay instead

- **disk's 9.6%, with no compiler work:** say the search as `Map.foldLeft`, or give std
  a `Map` search that does (the smallest `f key value` among those that are `Some`).
- **A loop that takes apart a cell a call has just returned** is what made joining
  lose. Returning a small constructor's fields without a cell would help every loop
  with an `Option`-returning helper, joined or not. loop-records.md §4 left results
  out; I have no figure for it.
- **A helper of 13 parameters costs some 60 cycles a turn more than one of 11**
  [measured, two shapes; 12 not tried]. A one-function loop of 12 shows no such step. Loop records adds up to 7 parameters to a
  loop, so it should be checked against the same edge.

## 7. Not checked

- No kernel or optimiser code was changed; every joined loop is hand-written source.
- The table in §3 carries numbers only, not counted values such as arrays or texts.
- Per site: whether functions inline, and how many elements pass. Sites are SW-7487's
  hand reading, good to about 10%.
- 2024's days from 11 on have no input here, so their sites (8 of the 66) weren't run;
  nor were the formatter and the roguelike.
