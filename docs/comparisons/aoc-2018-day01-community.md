# AoC 2018 day 1: community solutions in other languages

**Date:** 28 November 2026. **Our version:** `aoc/src/Aoc/Year2018/Day01/`,
with two part 2s (a bounded search and the modular method), both proved for
every list of changes. The puzzle: apply a list of frequency changes,
repeated forever, and find the first frequency reached twice.

**Sources.** The r/adventofcode "2018 Day 1 Solutions" megathread (post
`a20646`; 644 comments, 303 top-level, 227 with code), fetched through the
Arctic Shift archive in two requests. GitHub was searched with `gh`; its
code search hit a rate limit partway through. Below, `MT/<id>` means
`https://www.reddit.com/r/adventofcode/comments/a20646/2018_day_1_solutions/<id>/`.
The counts come from keyword matches over the archive, so treat them as
approximate.

## Summary

- **The usual part 2:** cycle the changes, keep a running sum, and stop at
  the first sum already in a seen-set. About 66 top-level comments use a
  built-in `cycle` (Haskell, Python's `itertools`, Elixir's `Stream.cycle`,
  Racket's `in-cycle`, Julia, OCaml, Factor). None bounds the search, so on
  an input that never repeats they loop forever.
- **Guessed limits:** the array languages stop at a length picked by hand:
  `1000000#x` in K, `1e6$input` in J, `200000#r` in Q (MT/eaua9k1,
  MT/eauag9c, MT/eaw4bmg). One MATLAB solution tried 10 passes, then 100,
  and still failed (MT/eaun733).
- **The modular method:** about 8 people solved part 2 without simulating:
  VikeStep (MT/eaukxu5,
  [gist](https://gist.github.com/CameronAavik/2cd37a899290da1e8ad43c6d51a28796)),
  chakravala (MT/eauea1p), CCC_037 (MT/eauhq2q), poyepolomi (MT/eaui1je),
  Jimpi27 (MT/eauaetp), ephemient's
  [Haskell](https://github.com/ephemient/aoc2018/blob/master/src/Day1.hs)
  and dang3rous (MT/eavxoqw). Each pass is pass 1 shifted by the net change.
  The method groups the first pass by remainder mod net, and the closest
  pair in a group meets first. VikeStep's write-up was the thread's
  best-voted explanation. These are the only solutions that answer "never"
  correctly, and none is proved. seaishriver's O(n) attempt (MT/eauqdhz)
  was shown incomplete. VikeStep's input `+10000000, -9999999` makes a
  simulation take 10⁷ passes.
- **No bound computed:** nobody computed one for a search. In a reply,
  CCC_037 remarks that only the first pass's values need searching
  (MT/eauuvgq). That is our `repeatFromFirstPass`, stated informally.
- **Proofs: one.** [Lysxia's Coq](https://github.com/Lysxia/advent-of-coq-2018/blob/master/sol/day01_2.v)
  builds `cycle` with `cofix`, as an `option Stream` because the list may be
  empty, and searches with `mfix`, so the search may run forever. It proves
  that if a first duplicate exists, the program outputs it. Its own TODO
  says the converse is missing. Nothing covers inputs that never repeat, and
  there is no termination proof. The Idris solutions prove nothing:
  - [dmalikov](https://github.com/dmalikov/advent-of-shame-2018/blob/master/src/Day01.idr)
    marks part 2 `partial`;
  - [jumper149](https://github.com/jumper149/AoC2018/blob/master/01/Main.idr)
    and
    [alrunner4](https://github.com/alrunner4/adventofcode2018/blob/master/Day1.idr)
    use a `Stream` search without proofs.

  No Lean, Agda, Dafny, F* or Isabelle solution was found.
- **Common pitfalls:**
  - a list as the seen-set: 15 or more solutions; minutes instead of under a
    second (MT/eauh2b1);
  - JavaScript's `%` going negative (MT/eaudj0w);
  - forgetting the starting 0;
  - Haskell's `read` rejecting `+5`.

## Features, against Stitchwort

| Trick | Where | Stitchwort |
|---|---|---|
| `firstRepeat . scanl (+) 0 . cycle` | Haskell, MT/eauhtle | Has it: `Stream.cycle` (on a `NonEmptyList`, so no `option`), `scan`, and a bounded, proved `findRepeat` |
| `.filter(\|f\| !seen.insert(*f))` | Rust, MT/eav2mwq | Added after this survey: `Set.insertNew` (SW-5056) |
| `reduce_while` / `fold_until` | Elixir, OCaml | `Stream.foldUntil` (bounded) |
| A lazy stream of every repeated value | Perl 6, MT/eaux7ft | Not total in general; `findRepeat n` is the total version |
| A `%` that never goes negative | the JavaScript complaint | `Int.%` is Euclidean |
| Reading `+5` | Haskell needs `T.signed T.decimal` | `Parse.int` accepts `+` and `-` |
| Group by residue in a comprehension | Haskell `TransformListComp` (ephemient) | No comprehensions; `Set.above` on `(group, level)` places does the work in ours |

## How ours compares

- **The search:** it follows the usual approach, but its bound is computed
  and proved. Everyone else loops forever or guesses a constant.
- **The modular version:** the same algorithm as VikeStep's, proved.
- **Scope of the proofs:** the parser in both directions, part 1, and both
  halves of each part 2. That is more than any other solution found; the
  nearest, Lysxia's Coq, is partial correctness of one direction.
