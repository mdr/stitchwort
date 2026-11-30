# AoC 2018 day 3: community solutions in other languages

**Date:** 29 November 2026. **Our version:** `aoc/src/Aoc/Year2018/Day03/`.
`coverage` counts how many claims cover each square inch (`Map.counts` over
every claim's points); part 1 counts the inches covered more than once, and
part 2 finds the claim whose inches all have count 1. (Written on
29 November, when that was the only version, unproved, at 3.5 s a run. The
day now also has array, quadtree, tiles, sweep-line and pairwise versions,
all but tiles proved; see the day 3 section of `aoc/NOTES-2018.md`.) The
puzzle: rectangular claims
`#123 @ 3,2: 5x4` on the fabric; the area covered by two or more claims, then
the one claim that overlaps no other.

**Sources.** The r/adventofcode "2018 Day 3 Solutions" megathread (post
`a2lesz`; 492 comments in the archive, 242 top-level, 183 with code),
fetched through the Arctic Shift archive in two requests. GitHub was
checked with `gh` for the repos the day 1 and 2 notes found. Below,
`MT/<id>` means
`https://www.reddit.com/r/adventofcode/comments/a2lesz/2018_day_3_solutions/<id>/`.
The counts come from keyword matches over the archive, so treat them as
approximate.

## Summary

- **Nearly everyone marks every square inch.** About 82 code comments
  mention `1000` (a fixed 1000×1000 array) and about 33 use a map keyed by
  point (`defaultdict`, `Counter`, `HashMap`, `fromListWith (+)`). The
  top-voted, mserrano's Python (#1 on both parts, MT/eazev7m), keeps a list
  of claim IDs per inch. u794575248's six lines are ours in Python:
  `Counter` over all squares, then `next(c for c in claims if all(fabric[s]
  == 1 for s in squares(c)))` (MT/eazoznn). glguy's Haskell is ours almost
  line for line: `cardinality . concatMap patchCoords`, then
  `all (1 ==) (Map.intersection fabric (cutFabric [patch]))`
  ([Day03.hs](https://github.com/glguy/advent2018/blob/master/execs/Day03.hs));
  so is L72_Elite_Kraken's OCaml (`Map.of_alist_reduce`, `List.for_all`,
  MT/eazyxuf).
- **Part 2, four ways.**
  - Recheck the claim's cells against the counts (ours, above; ChrisVittal's
    C checks the corner first and skips, 1 ms per part, MT/eb1htk3).
  - Record overlaps while marking, in one pass: mserrano's `overlaps[id]`
    sets, zSync1's `all.difference(&intersecting)` in Rust (MT/eazf2to; he
    first had `difference` the wrong way round), Ashandalar's and
    ChrisPenner's Haskell map each inch to a `Set` of IDs and subtract the
    union of the non-singletons (MT/eazlai1, MT/eb191cu).
  - Compare rectangles pairwise, no grid: drakmaniso's Go uses the standard
    library's `image.Rectangle` and `Overlaps` (MT/eazumbf), asterfield's
    Rust compares `Range`s (MT/ebfy69k); PostgreSQL's `cube` type with a
    GiST index, `~250ms` (blowjobtransistor, MT/eazk8oq, MT/eazkpst), and
    SQLite's `geopoly_overlap` (raevnos, MT/eazqw5w).
  - Count by area: dmalikov's Idris marks each inch `Single id` or `Many`,
    counts each ID's `Single` inches and keeps the claim whose count equals
    `sizeX * sizeY`
    ([Day03.idr](https://github.com/dmalikov/advent-of-shame-2018/blob/master/src/Day03.idr)).
- **Smarter than marking: few, and little measured.**
  - Quadtree divide and conquer: Infinisil's Haskell splits the
    1000×1000 field into quarters, keeping only the claims that meet each
    quarter, down to single inches or at most one claim; "0.25s for both
    parts", after plain lists were "horrible" (MT/eazq259). meepys did a
    quadtree in Kotlin, "fast", no figure (MT/eb12djj).
  - Disjoint tiles: AustinVelonaut keeps a set of non-overlapping
    rectangles and splits each new claim and every tile it meets into up to
    four, an idea from window managers' damage rectangles (MT/eb0wj5c);
    meepys "did pretty much this" (MT/eb13t0z). No timings.
  - Corner marks and a scan, i.e. a 2D difference array: Lysxia's Coq puts
    `+1`/`-1` at each rectangle's four corners in a sparse map, then sums
    along columns and rows, visiting only corner rows and columns, O(n log n)
    in the number of claims
    ([day03_1.v](https://github.com/Lysxia/advent-of-coq-2018/blob/master/sol/day03_1.v)).
    The only one found; nobody wrote "prefix sum", "cumsum" or "difference
    array" in the thread.
  - Line sweep: asterfield wanted one and "got stuck" (MT/ebfy69k); sim642
    judged inclusion-exclusion "quite an effort for part 1" (MT/eazunlj).
  - Sorted by top edge: Lysxia's part 2 sorts claims by `top`, and checks
    each against the following claims only while they start above its
    bottom (`take_while high_enough`)
    ([day03_2.v](https://github.com/Lysxia/advent-of-coq-2018/blob/master/sol/day03_2.v)).
- **Geometry libraries are general but slow.** phil_g's Python with
  `shapely` took 22 s, his Common Lisp 2D array 100 ms (MT/eb0g53c).
- **Array tricks.** cole-k's numpy adds 1 to a slice per claim,
  `rect[l:l+w, t:t+h] += 1`, and tests part 2 with
  `np.all(rect[...] == 1)` (MT/eazfg4q); 9 numpy solutions in all. will_bui's
  K one-liner (MT/eazi6cl) amends a `1000 1000#0` grid at index lists,
  "20s => 3s" in parallel. askalski wrote part 1 in CUDA, one thread per
  inch (MT/eb0cgoh). tehjimmeh's PowerShell packs a point into one integer,
  `(x -shl 16) -bor y`, instead of a tuple key: over a minute down to ~8 s
  (MT/eazmz87).
- **Parsing.** About 86 use a regex, mostly `re.findall(r'\d+')` and ignore
  the punctuation; about 12 `scanf` (`fmt.Sscanf("#%d @ %d,%d: %dx%d")`,
  MT/eazumbf; Lysxia's extracted OCaml uses `Scanf.sscanf`). Parser
  combinators are rare: glguy, RossPaterson, marxist_lemonist (MT/eazopm0).
- **Pitfalls.**
  - Off-by-one on edges: maybe-ac's Perl, "dang Perl inclusive range
    endpoints" (MT/eazfn2n); JanneJP, "god damn off by one errors"
    (MT/eb07geb). asterfield's ranges are `x..x+width + 1`, so two claims
    that only touch count as overlapping (MT/ebfy69k); it worked on his
    input.
  - A wrong overlap test: yyyc514 found two intact claims; his test missed
    rectangles crossing in a `+`, with no corner inside the other
    (MT/eb16sqr, his reply MT/eb5o9am).
  - Bounds: Unihedron typed 100 for 1000 (MT/eazf7om). Most assume 1000;
    ephemient's Haskell takes the bounding box with `sconcat` on a
    semigroup of areas (MT/eb0db94), and several compute `max(x + w)`
    (JanneJP, adas3x MT/eb8qjjz).
- **Proofs: one, of the naive part 1.** Lysxia's Coq proves
  `union_rectangles_count`: each entry of the summed matrix is the number of
  rectangles containing that point, with rectangles as sets of points
  (`l <= x < l + w /\ t <= y < t + h`). It is not taken on to the count of
  entries ≥ 2, and the fast corner scan (`count_overlaps2`) and part 2 are
  unproved. Idris:
  [dmalikov](https://github.com/dmalikov/advent-of-shame-2018/blob/master/src/Day03.idr)
  has `%default total` but `partial` solvers;
  [alrunner4](https://github.com/alrunner4/adventofcode2018/blob/master/Day3.idr)
  has a parser with `Text.Lexer` and no proofs. jumper149's repo has no
  day 3. No Lean, Agda, Dafny, F* or Isabelle solution was found.

## Features, against Stitchwort

| Trick | Where | Stitchwort |
|---|---|---|
| `Counter(squares)`, `fromListWith (+)`, `cardinality` | Python, Haskell (glguy) | `Map.counts` |
| `all (== 1)` over a claim's cells, `next(... if ...)` | Python, Haskell, OCaml | `List.all`, `List.find` |
| Fixed 2D array, `fabric[x][y] += 1` | most languages | `Array` (O(1) `set`/`modify` when unshared); no 2D array, so index `x + 1000*y` by hand |
| numpy slice update, `a[l:l+w, t:t+h] += 1`, `np.all(a[...] == 1)` | Python (cole-k) | No slicing of arrays or grids |
| Corner `+1`/`-1`, then scan (2D difference array) | Coq (Lysxia) | `PrefixSums` (proved summed-area table) is over `Nat`, so no `-1` corners; it can sum blocks of an existing grid |
| `image.Rectangle`, `Intersect`, `Overlaps` | Go std (drakmaniso) | No rectangle type; `Aoc.Common.Range` is one inclusive range with `contains`, no intersection |
| `Set` of IDs per inch, `S.\\`, `S.unions` | Haskell (Ashandalar) | `Set` and `Map` cover this |
| Bounding box by `sconcat` on a semigroup | Haskell (ephemient) | No `Semigroup`-style `sconcat`; a fold does it |
| `re.findall(r'\d+')`, `Sscanf("#%d @ %d,%d: %dx%d")` | Python, Go, OCaml | `Parse` combinators, no regex or scanf; ours is as short as the format string |
| `cube` + GiST index, `geopoly_overlap` | PostgreSQL, SQLite | Not applicable |

## How ours compares

- **Algorithm:** the common one, and the same as glguy's and
  u794575248's: count the claims on each inch, then recheck a candidate's
  inches. Part 2's test is the safe one (every inch covered exactly once),
  not a corner or edge test like yyyc514's, and our ranges are half-open
  (`0 ..< width`), so the off-by-one and touching-edges pitfalls can't
  arise. Nothing assumes a 1000-inch fabric.
- **Speed:** 3.5 s against Infinisil's 0.25 s Haskell quadtree and 1-100 ms
  for array solutions in C, C++ and Lisp. Most of ours is the ~467k map
  inserts, done once per part because the parts are kept separate. Options
  people used, if it matters: an `Array` indexed `x + 1000*y` (array
  solutions are the fast ones in this thread); or for part 2, a
  `PrefixSums` table of the "covered twice" inches, so a claim is intact
  when its block sums to 0, four lookups per claim instead of one per inch
  (nobody in the thread did this).
- **`Option`:** ours returns `None` if no claim is intact; many solutions
  take `head` or `[0]` and crash, or return the first of several.
- **Proofs:** none yet. Lysxia's Coq lemma is the natural first one here
  too: `coverage claims` at a point equals the number of claims containing
  it. Both parts' statements then follow the puzzle's wording.
