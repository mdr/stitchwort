# AoC 2018 day 6: community solutions in other languages

**Date:** 1 December 2026. **Our version:** `aoc/src/Aoc/Year2018/Day06/`.
`boundingBox` takes the smallest box holding every coordinate, and
`Box.locations` (in `Aoc.Common.Plane`, proved in `Proofs/Plane.sw`) lists
its locations. `findNearestCoordinate` takes `List.minAllBy` of the
distances and keeps the result only if it has one element (`Unique` or
`Tied`). Part 1 marks as infinite every coordinate that owns a location on
the box's edge, then counts the other owners' locations (`Map.counts`) and
takes the largest, `None` if every area is infinite. Part 2 counts the box's
locations whose total distance is under the limit, after a guard that fails
if any edge location's total plus the number of coordinates is under the
limit (each step out of the box adds that many), so the answer is never
silently short. Unproved, no spec yet. The puzzle: about 50 coordinates;
each grid location belongs to its unique Manhattan-nearest coordinate;
find the largest finite area, then count the locations whose total
distance to all coordinates is under 10000.

**Sources.** The r/adventofcode "2018 Day 6 Solutions" megathread (post
`a3kr4r`; 419 comments in the archive against the post's count of 399, 154
top-level, about 113 with code), fetched through the Arctic Shift archive in
two requests (`aoc-2018-day06-community/scripts/arctic.py`). GitHub was
checked with `gh` for glguy's, sim642's, mstksg's, Lysxia's (Coq) and
dmalikov's (Idris) 2018 repos; neither proof-language repo has a day 6, and
repo searches found no Lean, Agda or Idris 2018 day 6. Below, `MT/<id>`
means
`https://www.reddit.com/r/adventofcode/comments/a3kr4r/2018_day_6_solutions/<id>/`.
The counts come from keyword matches over the archive, so treat them as
approximate.

## Summary

- **The puzzle itself was wrong for an hour.** Eric Wastl's answer
  generator was wrong for about 20% of part 1 answers and 33% of part 2's
  until 1:42 after unlock; the day was dropped from the global leaderboard
  (topaz2078, MT/eb76843, and the moderators' running updates, MT/eb73mh8).
  The input files were fine, "the way I was producing answers was wrong"
  (MT/eb7782t). The top comments are people whose correct code was
  rejected (daveagp, MT/eb72j45); some got the star by entering their
  second-largest area (escheriv, MT/eb743yn; advanced_caveman,
  MT/eb74v80). Several solutions below were posted before the fix and
  debugged against wrong answers.
- **Part 1: brute force over a box, nearly everyone.** Each location is
  given its nearest coordinate by checking all ~50; no one posted a
  sweep or a real Manhattan Voronoi construction. The ways of telling
  infinite areas from finite ones:
  - **The edge rule, ours:** a coordinate that owns a location on the
    bounding box's edge is infinite. Most of the ~113 code comments do this
    (a loose keyword match finds edge tests in about 80; many of those are
    on a fixed `0..max` grid rather than the tight box, which works the
    same). TellowKrinkle (Swift, #30/#19, MT/eb722xk), mstksg's Haskell
    `cleanVoronoi`
    ([reflections](https://github.com/mstksg/advent-of-code-2018/blob/master/reflections.md#day-6)),
    NeilNjae (MT/eb7ebts), chicagocode's Kotlin (MT/eb9c0s8), ephemient
    (MT/eb8rg5p), Smylers' Perl, which drops an area from contention the
    moment it touches the edge (MT/eb8qeyu). gburri's F# writes `-1` into
    the area and never counts it again (MT/eba0vj4); mserrano (#3/#1)
    subtracts `1 << 31` from it instead (MT/eb729md).
  - **Run twice and keep the areas that don't change**, about 6:
    tangentialThinker (C++, #8/#4: "run it twice with large bounds, and
    then ignore the outputs that change", -4000 to 4000, MT/eb723jj), Zarel
    (-400..800 then -450..850, MT/eb7289c), semi225599's Haskell (margin 0
    then 10, `zipWith f (go 0) (go 10)`, MT/eb73ve0), will_bui's K, whose
    second run adds two points beyond the corners to widen the grid
    (MT/eb8mbz4), and glguy's Haskell on GitHub, which compares the box
    with the box one larger
    ([Day06.hs](https://github.com/glguy/advent2018/blob/master/execs/Day06.hs)).
    Any margin of 1 or more is exactly the edge rule: an area that owns an
    edge location also owns the location one step out, so it grows; a
    finite one doesn't.
  - **A far-away ring:** a coordinate is infinite if it is nearest to some
    point far outside. blowjobtransistor's PostgreSQL builds rings at three
    times the maximum with the `cube` extension (MT/eb75msw); BalbinHS's
    Elixir checks "a really far away point" and asks for something better
    (MT/eb7jqrf). Sound only if the ring is far enough, which no one argued.
  - **Flood fill or BFS from each coordinate**, about 4: udoprog's Rust,
    a `VecDeque` BFS per coordinate that marks cells `Conflicted` on ties
    (MT/eb7lzio); ephemient's Haskell, the same in `runSTArray`, who
    concluded it was "still O(W·H·N), even if constrained" (MT/eb8rg5p);
    hobLs kept a BFS for both parts (MT/eb92bjd); Smylers and __Abigail__
    chose brute force because part 2 needs every distance anyway
    (MT/eb8qeyu, MT/eb7i86g). No
    one ran one BFS from all coordinates at once; sim642 suggested it
    (MT/eb79e4j).
  - **Library distance matrices:** scipy's `cdist(..., 'cityblock')`
    (om_henners, MT/eb7c8lk; wleftwich, MT/eb83rds), numpy `argmin`
    (wimglenn, MT/eb7a0zn), Mathematica's `Nearest` with
    `DistanceFunction -> ManhattanDistance` (agent_who_glows, MT/eb8kdd1).
    brunhilda1 recommended k-d trees (MT/eb7428b, 12 points), and
    InDirectX4000 linked a Code Golf thread on Voronoi diagrams
    (MT/eb76ky3).
- **Justifying the edge rule.** Most stated it ("they'd extend to
  infinity", sim642). Three argued it. sophiebits: "taking one axis-aligned
  step towards the box of points is always part of a shortest path"
  (MT/eb7a5m4), in reply to zawerf's "I can't formally prove it"
  (MT/eb799jf). po8 sketched a proof in two parts: a region that reaches
  the edge can't be caught up with, and a region that leaves the box must
  cross the edge, since its locations form a connected set
  (MT/eb7axrw); Frodolas pointed out that the "outside the box" half needed
  more (MT/eb7dlay). DrugCrazed put it the way our doc comment does: "If
  something touches the outside, then everything that's an extra step
  outside the grid must be closest to the thing that it touches"
  (MT/eb7bola). jldugger noted that in the Euclidean plane a finite region
  can stick out of the box, and hoped Manhattan distance prevents it
  (MT/eb79cj7); teddim noted how much easier Manhattan distance makes
  this than Euclidean (MT/eb74bc7).
- **Part 2's outside: mostly ignored.** About 7 in 8 count only the box
  (or a `0..max` grid). Several said so: NeilNjae ("no particular reason why
  the safe region would fit within the same box ... Still, it seems to
  work"), sim642, mschaap ("can't be bothered to fix that", MT/eb7djta),
  marcusandrews (MT/eb88nxs), IndieBret, who drew the region, saw a circle
  inside the box and guessed it is "a property of how the input points are
  generated" (MT/eb78l10). pnwamk gave the counterexample, two points
  `(0,0)` and `(1,1)` (MT/eblq6sy), and found it "sort of a universal
  assumption" (MT/ebmmpn6). The others:
  - **Pad by limit / n**, about 7: mserrano's `10000/len(d)` plus 1, which
    sophiebits explained: at that distance from the nearest coordinate
    you are that far from every one (MT/eb76mrz); semi225599 (`n `div`
    length xs`), andreyrmg's Rust (`distance / points.len() + 1`,
    MT/eb89v7y), wlandry's C++ (MT/eb768x3), 0xd4s (MT/eb85g7m),
    ephemient (`radius = limit `div` length input`).
  - **A fixed large grid:** iamnotposting's Rust -400..=1000 (MT/eb72tyh),
    dramforever's J `i: 1000` (MT/eb76ydf), GeneralYouri reran at -1000 to
    1400 and got the same answer (MT/eb8lca0). DrugCrazed suggested padding by the full
    10000.
  - **Grow from the middle until nothing qualifies**, exact with no box:
    glguy starts at the median of the x's and y's (where the total is
    smallest) and flood-fills the region, which is connected; udoprog
    seeds a BFS from every in-box qualifying location; hobLs starts from
    the mean (MT/ebahxq5); jeffjeffjeffrey walks rings outward from the
    centroid until a ring has no safe location (MT/eb7qijw). Saluev showed
    the region is convex: the condition is the conjunction of 4^n linear
    inequalities, one per choice of signs (MT/ebm57cl).
  - **Separate the axes:** ephemient notes Σ(|x−xᵢ| + |y−yᵢ|) =
    Σ|x−xᵢ| + Σ|y−yᵢ|, so computes one total per column and one per row
    (each over the box padded by `limit div n`) and counts the pairs whose
    sum is under the limit, with no per-location work over the
    coordinates: `length $ filter (< limit) [dx + dy | dx <- dxs', dy <-
    dys']`.

  Nobody checked the edge at run time as our guard does.
- **Argmin with ties.** The common forms: sort the distances and compare
  the first two (`sorted(...)[:2]`, Kotlin `sortedBy { it.second
  }.take(2)`, OCaml `List.sort` then `List.group`, Haskell `take 2 $
  sortOn snd`); a running minimum with a tie flag (gburri, mserrano); or
  all minima and a length test, ours. mstksg's Haskell sorts, groups by
  distance, takes the first group and matches it with `(closestSite, _) :|
  []` "to prove that this 'first list' has exactly one item", the same as
  our `[only]` match. Array languages: will_bui's K `closest:{$[1=#w:&x=min
  x;*w;0N]}` (the indices where `x` is its minimum; the first if there is
  only one, else null), streetster_'s Q the same with `sum m`
  (MT/eb762pj). wimglenn's numpy calls `argmin` on each row and on each
  row reversed: a tie exactly when the two disagree (`ties = d != n - 1 -
  np.fliplr(ds).argmin(axis=1)`). sim642's Scala library has
  `minStrict`, a minimum that returns `None` on a tie
  ([Day6.scala](https://github.com/sim642/adventofcode/blob/master/src/main/scala/eu/sim642/adventofcode2018/Day6.scala));
  Mathematica's `Nearest` returns every nearest element, so
  agent_who_glows keeps `Length[#] == 1`.
- **Languages near ours.** Haskell: mstksg (`M.fromSet (labelVoronoi
  sites)` over `Ix.range` of the box, and the bounding box in one pass by
  `foldMap1` into `(Min x, Min y, Max x, Max y)`), glguy, semi225599,
  NeilNjae, ephemient, zqvt ("Eyeballed the solutions for fast growers /
  limit", MT/eb76gnn). OCaml: fftk2 (MT/ebtdss7). F#: gburri, azatol
  (MT/eb7lti3). Scala: sim642. Kotlin: chicagocode
  (`groupingBy { it }.eachCount()`), ephemient, Bruinbrood, jerzychalupski,
  nutrecht. Rust: udoprog, aurele, andreyrmg, iamnotposting, sotolf2,
  Dutch_Gh0st, wzkx. Clojure: atomic_cheese, alexmeli. Array languages:
  K (icendoan, MT/eb7h97d, and will_bui), Q (streetster_), J (wzkx's part 2,
  `+/(10000>[:+/[:+/[:|v&(-"1 _))"1 ...`, MT/eb9aooq, and dramforever's).
  No Lean, Idris, Agda, Coq, PureScript, Elm, APL, BQN or Uiua.
- **Pitfalls.**
  - The wrong edge rule: treating the coordinates that lie on the box's
    edge as the infinite ones, rather than the owners of edge locations.
    ralfixx's Tcl gave a wrong answer until a plot showed why (MT/eb7cnpq);
    po8 found an interior coordinate whose area "leaks out" upwards in a
    one-wide column (MT/eb7axrw; owner of an edge location, so our rule
    catches it); cerrosafe hit the same (MT/ecapmle).
  - Counting the clipped part of infinite areas. agent_who_glows' first
    Mathematica didn't remove infinite areas at all; thefalse's
    five-coordinate counterexample breaks it (MT/ec05fr0). sim642's Scala
    removes the edge *locations* and keeps their owners' inside
    locations (`grid.filterKeys(pos => pos.x != min.x && ...)`), so an
    infinite area's inside still counts. Not in the thread, checked for
    this note: with coordinates at the four corners of a 20×20 box and a
    plus of five in the middle (`(0,0) (20,0) (0,20) (20,20) (10,10)
    (12,10) (8,10) (10,12) (10,8)`), the answer is 1 (the centre), and
    sim642's rule gives 28, a corner.
  - Off-by-one boxes. fftk2's OCaml builds the grid with Base's
    `List.range`, whose end is exclusive by default
    ([list.mli](https://github.com/janestreet/base/blob/master/src/list.mli)),
    so the box's right column and bottom row are missing and their edge
    tests never fire; om_henners pads by `-1` and `+2` "to ensure all
    points are within the grid".
  - Order of evaluation. chicagocode's Kotlin adds to the `infinite` set
    inside a lazy `Sequence` that `filterNot { it in infinite }` reads in
    the same pass; sequences process one element at a time through every
    step, so on our reading a location counted before its owner's first
    edge location is reached is still counted.
  - Part 2 in a box, above. Also sim642's part 2 gave 45 on the example
    because he mapped a `Set` of coordinates to distances, which merged
    equal distances.
  - Crashes on small inputs: `take 2` of the sorted distances
    pattern-matched as a pair (zqvt, sim642's first version) fails with one
    coordinate.
- **Proofs: none.** The nearest are sophiebits' and po8's arguments for
  the edge rule, sophiebits' for part 2's padding, and Saluev's convexity
  argument. glguy's doc comments state the part 2 argument (median start,
  connected region) but don't prove it. No Coq, Lean, Idris or Agda
  solution exists for this day in the repos checked.

## Features, against Stitchwort

| Trick | Where | Stitchwort |
|---|---|---|
| Unique argmin, `None` on a tie: `minStrict`, K `$[1=#w:&x=min x;*w;0N]`, `:| []` match | Scala (sim642), K, Haskell (mstksg) | `List.minAllBy` then match `[only]`; it is `minBy` then `filter`, two passes and a list built. No `minUniqueBy` |
| Bounding box in one pass: `foldMap1` into `(Min, Min, Max, Max)`; glguy's `boundingBox`; sim642's `Box.bounding` | Haskell, Scala | Four `NonEmptyList.minimumOf`/`maximumOf` passes in the day; `Aoc.Common.Plane` has `Box` but no `Box.around` for a non-empty list of points |
| All points of a box: `Ix.range (lo, hi)`, `box.iterator`, `List.cartesian_product` | Haskell, Scala, OCaml | `Box.locations`, proved |
| Inclusive Int ranges: `minX..maxX`, `[x0..x1]`, `-400..=1000` | Kotlin, Haskell, Rust | `..<` and `..=` are `Nat` only (and `new` types over `Nat`); `Box.locations` offsets from `low` by `Nat` |
| Count per key: `groupingBy{}.eachCount()`, `Counter`, `fromListWith (+)`, `Tally` | Kotlin, Python, Haskell, Mathematica | `Map.counts` |
| Edge test on a box: `onEdge`, `x in (min_x, max_x)` | most | Written in the day (`onEdge`); no `Box.onEdge` or `Box.edge` in `Aoc.Common` |
| Grow the box by a margin: `range (left (above lo), right (below hi))` | Haskell (glguy) | No `Box.grow`; a record update |
| Separable sums: one total per column, one per row, then pairs | Haskell (ephemient) | Expressible with a comprehension over two lists; nothing in std for it |
| Flood fill from a seed until nothing qualifies | Haskell (glguy), Rust (udoprog) | No generic BFS or flood fill in std; days write their own |
| Distance matrices: `cdist(..., 'cityblock')`, numpy `argmin` with `fliplr` for ties | Python | No arrays of arrays or broadcasting |
| Outer products: K `x-\:/:y`, J `(,"0/~ i: 1000)` | K, J | Comprehensions with two generators |
| `Nearest[..., DistanceFunction -> ManhattanDistance]` | Mathematica | None; `Coords.distance` and `minAllBy` |
| `List::AllUtils minmax`, `Syntax::Keyword::Junction any` | Perl (Smylers) | No one-pass `minMax`; `any` over a list is `List.any` |

## How ours compares

- **Algorithm:** the common one, and close to mstksg's: the box's
  locations, a unique nearest coordinate by a pattern match on the
  minima, the edge rule, `Map.counts`, maximum. The edge rule is the
  exact form of the "run twice" family (any margin of 1 or more gives the
  same set of finite areas), with no second pass.
- **Correctness:** none of the thread's part 1 pitfalls applies. Ours
  removes the *owners* of edge locations (not the coordinates on the edge,
  not just the edge locations), and the box includes both its edges.
  Ties are `Tied`, counted for no one. Two identical coordinates are tied
  everywhere, so each owns nothing; mserrano's `closest != (px, py)`
  treats them as one. Puzzle inputs have no duplicates, but a spec would
  have to say which reading it means.
- **Part 2's outside:** ours is the only one in the thread that checks at
  run time instead of padding, ignoring or arguing. The guard is sound:
  every location outside the box is at least one step out from the box
  location nearest it, and each step outward adds `n` to the total. It
  fails where the padded solutions (mserrano, ephemient, semi225599) would
  still answer, such as pnwamk's two points. ephemient's separable sums
  over a box padded by `limit / n` would answer every case, without the
  `n`-fold cost of padding: one total per column and per row, then only
  additions per location.
- **`Option`:** part 1 returns `None` when every area is infinite, where
  most code calls `max()` on a possibly empty list, `.unwrap()`, or `!!`.
- **Speed:** not measured here. The thread's brute-force solutions report
  47 ms (wlandry's C++) to 2½ minutes (mschaap's Perl 6); mstksg's Haskell
  takes 357 ms for part 1 and 83 ms for part 2. The cost is ~120k
  locations × 50 coordinates, for both parts, done twice for part 1
  (`minBy`, then `filter`).
- **Proofs:** none here or in the thread. The natural statements, in the
  order the thread argued them: (1) a coordinate that owns an edge
  location owns every location further out along that row or column (so
  its area is infinite); (2) a location outside the box has the same
  owner, or the same tie, as the box location nearest it (so every finite
  area lies in the box, and part 1's answer is the largest area among the
  owners of no edge location); (3) a location outside the box has a total
  at least its nearest box location's plus `n` (part 2's guard). All three
  come down to one lemma: stepping away from the box changes the distance
  to every coordinate by exactly +1.

## Suggestions for Stitchwort

- **std, adopt:** `List.minUniqueBy` / `maxUniqueBy` returning `Option a`,
  `None` on a tie or empty list (sim642's `minStrict`), one pass, with a
  lemma relating it to `minAllBy`.
- **std, adopt:** a one-pass `NonEmptyList.minMaxOf` (Perl's `minmax`,
  mstksg's `foldMap1` into `Min`/`Max`).
- **language, consider:** `Int` ranges for `..<` and `..=` (Kotlin
  `minX..maxX`, Haskell `[x0..x1]`); `Box.locations` and the thread's
  loops would read directly.
- **Aoc.Common, adopt:** `Box.around (points: NonEmptyList (Coords f))`,
  the bounding box (glguy, sim642 and mstksg all have one), replacing
  day 6's `boundingBox`.
- **Aoc.Common, adopt:** `Box.onEdge` and `Box.edge` (the edge locations),
  proved against `Box.contains`; and `Box.grow (by: Nat)`.
- **Aoc.Common, consider:** a generic flood fill from a seed (glguy's
  `search`, udoprog's BFS), for this part 2 and later grid days.
- **day 6, adopt:** use `minUniqueBy` in `findNearestCoordinate` once it
  exists.
- **day 6, adopt:** the three lemmas above (edge owner is infinite,
  outside locations take the nearest box location's owner, outside totals
  exceed the edge's by `n` per step), as the day's spec and proofs.
- **day 6, consider:** part 2 by ephemient's separable sums over the box
  padded by `limit / n`, total with no guard, and fewer distance
  computations than the current box.
- **day 6, adopt:** a test for the pitfall others hit: the 9-coordinate
  example above (answer 1; dropping edge locations only gives 28), and
  po8's leaking-column example.
- **day 6, decide:** what duplicate coordinates mean (tied everywhere, as
  now, or one coordinate), and state it in the doc or the spec.
