# AoC 2018 day 2: community solutions in other languages

**Date:** 29 November 2026. **Our version:** `aoc/src/Aoc/Year2018/Day02/`.
Part 1 counts letters with `Map.counts` and is proved to match the puzzle's
wording; part 2 files each ID under its templates (one position blanked)
and is not proved yet. The puzzle: a checksum of IDs with some letter
exactly twice or three times, then the two IDs that differ at exactly one
position.

**Sources.** The r/adventofcode "2018 Day 2 Solutions" megathread (post
`a2aimr`; 469 comments, 268 top-level, 217 with code) and the side thread
"A linear time solution" (post `a2damm`, 46 comments), fetched through the
Arctic Shift archive in four requests. GitHub was searched with `gh`. Below,
`MT/<id>` means
`https://www.reddit.com/r/adventofcode/comments/a2aimr/2018_day_2_solutions/<id>/`
and `LT/<id>` the same under `a2damm`. The counts come from keyword matches
over the archive, so treat them as approximate.

## Summary

- **Part 1 is one idiom:** count each letter (`Counter`, `group . sort`,
  `GroupBy`, `fromListWith (+)`), then ask whether 2 and 3 are among the
  counts. About 66 code comments use a counter or grouping. The one pitfall
  reported is counting an ID once per letter rather than once (vash3r,
  MT/eawjjxk). askalski's top-voted Perl sorts each ID's letters and finds a
  run of exactly two with a regex (MT/eawmvjq).
- **Part 2 is mostly pairwise:** nearly every solution compares all pairs
  by Hamming distance (`zip` and count mismatches, about 68 use `zip`).
  About 13 call a Levenshtein or `EditDistance` library (Philboyd_Studge
  MT/eawkw4l, wjholden's Mathematica MT/eawmmvf, several PHP). On
  equal-length IDs that equals Hamming distance; EngCanuck's
  Damerau-Levenshtein (MT/eayzzlt) would also accept a swap of two letters,
  and difflib's `SequenceMatcher` ratio is a heuristic (galaxyWanderer
  "did not trust the ratio", MT/eaxtjdp).
- **Early exit in the comparison:** glguy's `offbyone`
  ([Haskell](https://github.com/glguy/advent2018/blob/master/execs/Day02.hs))
  walks two IDs until the first mismatch, then compares the rests with
  `==`, returning the common letters as a `Maybe`. Solonarv's `close`
  ([Haskell](https://github.com/Solonarv/adventofcode-2018/blob/master/haskell/day02/Day02.hs))
  and Lysxia's `distance_one` (Coq, below) do the same.
- **Delete one position, look for a repeat:** about 16 people avoid pairs.
  Two variants:
  - per column: delete column i from every ID and look for a duplicate
    (miguelos MT/eawjq68, lowpass MT/eaxg4ka, bsamseth MT/eaxi58g, CryZe92
    LT/eaxj6eq; xthexder's bash
    `cut -b{} --complement | sort | uniq -d`, MT/ebevihx);
  - one pool, our templates: a placeholder in place of the letter (`_` in
    VikeStep's F# MT/eawnmb5 and Python LT/eaxco3u, `.` for
    LieutenantSwr2d2 MT/eawwlvh, `*` for PentakilI LT/eaxlw37), or
    RossPaterson's `(position, rest)` keys, sorted and counted in
    O(nk log n), with a note that the quadratic version is faster on the
    real input ([Haskell](https://github.com/RossPaterson/advent-of-code/blob/master/2018/Day02.hs)).
  The regex solutions do the same search with backreferences,
  `^\1.\2$` (Tarmen MT/eax8s0p, askalski MT/eawmvjq). Two tries, by
  h-armonica (LT post) and koordinate (MT/ebcceqx), are the elaborate end.
- **A wrong pool:** chewitt95 (MT/eayr47l) and yeled_kafot (LT/eaxihgd)
  pool deletions from every position without the position, so `abc` and
  `cab` (both `ab` after one deletion) would wrongly match. It worked on
  their inputs.
- **Sort, then compare neighbours:** about 7 (scottkuma MT/eax5vrc,
  andrewsredditstuff MT/eb2vy3y, ThereIsNoCode MT/eay4gia, vypxl
  MT/eax6ce8, keepitsalty MT/eaxpi8j, wzkx's J MT/eaxgq1e, sugoiuguu
  LT/eax6noj). It is wrong when the difference is early: Infinisil's
  `abc, ade, bbc` (quoted in andrewsredditstuff's edit, MT/eb2vy3y) and h-armonica's `abc, xaa, xbc` (LT/eax9aax) put another
  ID between the pair. blorporius was glad his difference "was not in the
  first character" (LT/eayae0m).
- **Other wrong tests:** nonphatic's Haskell used multiset difference,
  `length (ls \\ rs) == 1`, which ignores positions; NeilNjae's reply gives
  `"abcd" \\ "bcaa"` = `"d"` (MT/eawjtx9). pigpenguin hard-codes the answer
  length, `(== 24) . length` (MT/eawsipf).
- **Duplicates and "exactly one pair":** a repeated ID shares every
  template, so it fools the delete-one solutions. Only miguelos's
  `.Distinct()` guards against it; Solonarv, TheMuffinMan616 (MT/eawklvm)
  and andrewsredditstuff skip equal pairs. Everyone assumes one answer and
  takes the first (`head`, `next`, `exit()`).
- **Proofs: none complete.**
  [Lysxia's Coq part 1](https://github.com/Lysxia/advent-of-coq-2018/blob/master/sol/day02_1.v)
  states our spec almost word for word (`has_n n xs := exists c, n_occurs c
  xs = n`) and proves `collect_correct` (our `Map.getOrCounts`). The main
  theorem proves the "twice" half, `admit`s the "three times" half and ends
  in `Abort`, so it is not accepted.
  [Part 2](https://github.com/Lysxia/advent-of-coq-2018/blob/master/sol/day02_2.v)
  is pairwise with no spec. Idris:
  [alrunner4](https://github.com/alrunner4/adventofcode2018/blob/master/Day2/Part2.idr)
  types IDs as `Vect width Char` under a dependent pair, so all IDs have one
  length, but drops lines of other lengths and uses `assert_smaller`;
  [dmalikov](https://github.com/dmalikov/advent-of-shame-2018/blob/master/src/Day02.idr)
  and [jumper149](https://github.com/jumper149/AoC2018/blob/master/02/Main.idr)
  (holes such as `?unequalLengths`) prove nothing. No Lean, Agda, Dafny, F*
  or Isabelle solution was found.

## Features, against Stitchwort

| Trick | Where | Stitchwort |
|---|---|---|
| `Counter(id).values()`, `map length . group . sort` | Python, Haskell | `Map.counts` and `.values`, with `Map.getOrCounts` proved |
| `[r \| x:xs <- tails inp, y <- xs]` | Haskell (glguy, ephemient) | `List.pairs` (each element with each later one) |
| `offbyone`: stop at the first mismatch, then `==` | glguy, Lysxia, Solonarv | Not in std; no Hamming distance either |
| `catMaybes (zipWith keepIfSame xs ys)` | Haskell | `List.zipWith` and `List.somes` |
| Group under several keys at once | F# `Seq.concat \|> Seq.groupBy` | `Map.groupBy` takes one key; our `groupByMulti` is local |
| Set with early return on the first repeat | Python (LieutenantSwr2d2) | `Set.insertNew`; no list-level "first element seen twice" (`Stream.findRepeat` is for streams) |
| `.Distinct()` | C# (miguelos) | `List.unique`; `List.dedupAdjacent` (was `List.dedup`, renamed by D3804) drops only adjacent repeats |
| `cut -b{} --complement \| sort \| uniq -d` | bash (xthexder) | `List.removeAt` per column, then a repeat search |
| Backreferences, `^\1.\2$` | Perl, vim | No regex in std |
| `Vect width Char`, one length for all IDs | Idris (alrunner4) | `Vec` exists; our IDs are `Text` of any length |

## How ours compares

- **Part 1:** the usual algorithm, with the proof Lysxia's Coq started and
  aborted: `hasLetterTimesCorrect`, for every nonzero count.
- **Part 2:** the pooled-template method of VikeStep, LieutenantSwr2d2 and
  RossPaterson, with `None` as the blank, so no placeholder can clash with a
  letter and positions can't be confused as in chewitt95's. It finds the
  whole multimap rather than stopping at the first repeat.
- **Duplicates:** `solvePart2` drops them with `List.unique`, so a
  duplicate ID never matches itself. This survey caught that the first
  version used `List.dedup` (since renamed `List.dedupAdjacent`, D3804), which removes only adjacent repeats
  (std/List/Sort.sw): `abc, xyz, abc` kept both copies and reported `abc`.
  The test "a duplicate ID apart from its copy doesn't match" now covers it.
- **Scope of the proofs:** part 1 only, so far; parser and part 2 are
  unproved. That is still the only completed proof found for this day.
