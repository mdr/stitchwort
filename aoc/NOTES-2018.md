# Friction report: Advent of Code 2018 in Stitchwort

What was awkward, missing or surprising while writing 2018's days (now in
`aoc/src/Aoc/Year2018/`). Written by Matt, with Claude helping, in a copy of
`aoc/` and then a worktree, from 27 to 29 November 2026. Day 1 was checked
on main at e54eec08d.

## Day 1: Chronal Calibration

Each line is a change of frequency (`+6`, `-3`). Part 1 is the frequency
after all the changes, starting from 0. Part 2 repeats the list over and
over, and asks for the first frequency reached twice. On Matt's input the
answers are 582 and 488.

The day has two solutions to part 2, and both are proved correct for every
non-empty list of changes:

- **`solvePart2`, a bounded search.** It cycles the changes as a
  `Stream`, takes running sums with `scan`, and searches them with
  `findRepeat`, up to a bound worked out from the first pass:
  `passesToCheck` passes. Those come from the pass's net change and its
  lowest and highest frequencies. The argument: any repeat slides back,
  along its "repeat lines", to one that starts in the first pass and ends
  within the bound. So a search of the bound that finds nothing means
  nothing ever repeats, and `None` is right (`part2None`).
- **`solvePart2Modular`, the modular method from the community thread**
  (see [docs/comparisons/aoc-2018-day01-community.md](../docs/comparisons/aoc-2018-day01-community.md)).
  It needs no simulation:
  - each first-pass frequency gets a place `(group, level)`, the remainder
    and quotient by `|net|`, measured in the direction the passes move;
  - `Set.above` finds each line's nearest neighbour in its group;
  - the earliest meeting is the answer.

  This takes about `L log L` steps, however many passes the repeat takes.
  On `+10000000, -9999999` it answers at once, where the search would walk
  through 2×10⁷ moments.

Proved (`Proofs/`): the parser, sound and complete (`Parse.int`'s
looser reading, so a bare `5` is allowed); part 1 against the spec; and for
both part 2s, that `Some` is the first repeat (`Spec.FirstRepeat`) and that
`None` means no frequency is ever reached twice (`Spec.NeverRepeats`),
in `part2Correct` and `modularCorrect`.

### Friction, and what became of it

- **`?` in tests.** A test that runs into an open goal gave a check error.
  Matt expected a runtime failure of that test. Reported to the
  orchestrator.
- **No `Stream.cycle`, and `findRepeat` gave positions only.** Both were
  added (SW-5019, SW-5020): `findRepeat` now returns a `Stream.Repeat` with
  the value and both positions.
- **`List.scanLeft` returned a `List`,** so `Pass.ofChanges` had to go back
  to lists for `last`, `minimum` and `maximum`. It now returns a
  `NonEmptyList`, and `NonEmptyList.scanLeft` and `NonEmptyList.sum` were
  added.
- **An impossible `[]` arm was needed in a nested `match`.** An unnamed
  inner `match` on a variable that an outer `match` had refined didn't see
  that the case was impossible. Naming the inner match, or adding a `let`,
  made it see it. This has been fixed: the arm now warns `W-UNREACHABLE`,
  and it is deleted.
- **`match h: e with` reads like a type annotation,** since `:` elsewhere
  means "has type". Raised with `match e as h with` and `match h = e with`
  as alternatives. It is used about 2,450 times.
- **A long conjunction as a conclusion.** `Stream.findRepeatSome` concluded
  a chain of six `∧`s, picked apart by position. It is now the record
  `Stream.FoundRepeat`, with named fields (`repeat.valueAtAgain`). The rule
  for long conclusions is in the proving guide (SW-5048, D3782).
- **General lemmas proved locally.** These moved to std, and the day now
  uses std's:
  - SW-5056: `Stream.takeSuccLast`, `cycleTakeWithin` and
    `cycleSumPass(es)`; `List.scanLeftLast`; `Int.absNonneg`, `absLe`,
    `ltOfMulLtMul` and `ltDivSuccMul`; and `Set.insertNew`.
  - SW-5058: `Int.addMulDivMod`, `Pair.lessIff` and
    `Set.aboveLeOfContains`.
- **Minor points:**
  - `match some` saves the `Some` and the `| _ => None` arm of a lookup;
    it was easy to forget.
  - A goal prints the net change as
    `NonEmptyList.lastFrom (changes.tail.scanLeft …)`, which is noisy.
  - `algebra [h * net]` failed with an unhelpful message; the coefficient
    has to come first (`net * h`).
- **A pattern repeated across days:** each day defines its own
  `Fail.toResult (() => parseX input)` helper for tests and proofs (here
  `tryParseChanges`). It could go in `Aoc.Common` or std.

## Day 2: Inventory Management System

Each line is a box ID of lowercase letters. Part 1 is a checksum: the
number of IDs with some letter exactly twice, times the number with some
letter exactly three times. Part 2 finds the two IDs that differ at exactly
one position, and gives the letters they share. On Matt's input the answers
are 7350 and `wmlnjevbfodamyiqpucrhsukg`.

- **Part 1** counts each ID's letters with `Map.counts` and looks for 2 or
  3 among the counts (`BoxId.hasLetterTimes`).
- **Part 2 is Matt's design: templates in a multimap.** Each ID is filed
  under its templates, the ID with one position blanked out
  (`List (Option Char)`, `None` at the blank), by `groupByMulti`. Two
  different IDs share a template exactly when they differ only at its blank,
  so a template filed under two IDs is the answer, minus the blank. Duplicate
  IDs are dropped first with `List.unique`, since two copies of one ID share
  every template. No pair of IDs is ever compared.

Proved (`Proofs/`): part 1 against the puzzle's words, for any nonzero
count (`hasLetterTimesCorrect`; an absent letter occurs 0 times but isn't
among the counts, so `times ≠ 0` is needed). Part 2 is sound and complete
against `Close` (the same length and a Hamming distance of 1) and
`commonLetters` (`part2Sound`, `part2Complete`). The parser isn't proved:
it would repeat day 1's. The community survey is in
[docs/comparisons/aoc-2018-day02-community.md](../docs/comparisons/aoc-2018-day02-community.md).

### Friction, and what became of it

- **`List.dedup` removed only adjacent repeats.** The first part 2 used it to
  drop duplicate IDs, and `abc, xyz, abc` gave a wrong answer; the survey
  caught it. It is now `List.dedupAdjacent`, and `.dedup` is an error naming
  `List.unique` (D3804, SW-5138).
- **No way to take just the key or the value from a `Map` search.**
  `Map.findKey`, `Map.findValue` and `Map.findMap` were added, with their
  lemmas, and so were the part 1 proof's `Map.memValues` and
  `Map.memCountsValues` (SW-5133).
- **Std's namespaces are closed to programs.** `Map.groupByMulti` was
  refused (`E-STD-NAMESPACE`), so it is a plain `groupByMulti` in the day.
- **Two records with the same field name.** With `letters` on both `BoxId`
  and `Template`, every bare `{ letters = … }` in the tests stopped
  checking, so `Template`'s field became `slots`. The error is SW-5149.
- **Proof friction**, filed: a `calc` step holding a `let`-bound lambda fails
  (SW-5146); a `calc` written from a goal that a `match` has already
  rewritten no longer matches (SW-5147); or-patterns across several
  scrutinees don't parse (SW-5148); and which std a binary reads isn't
  obvious (SW-5150).
- **New syntax and lints arrived mid-day,** and were taken up: list
  comprehensions (the `L-COMPREHENSION` hint, in `groupByMulti`), method
  sections (`L-METHOD-SECTION`), and `a ..< b` for `List.range`.
- **General lemmas proved locally,** not yet in std: about 25 in
  `Proofs/Lemmas.sw`, on `groupByMulti`, `zip` and `count`, `List.set` with a
  blank, and distinct lists.

## Day 3: No Matter How You Slice It

Each line is an Elf's claim on a rectangle of fabric, `#123 @ 3,2: 5x4`.
Part 1 counts the square inches within two or more claims; part 2 finds the
one claim that overlaps no other. On Matt's input (1,253 claims) the
answers are 103806 and claim 625.

The day was a tour of ways to solve one puzzle, so it has six:

- **Map** (`Day03.sw`, the main one): `Map.counts` over every claim's
  inches, then the counts above 1, and the claim whose inches all count 1.
- **Array** (`Fabric.sw`): the same counts in a flat array indexed
  `y * width + x`.
- **Quadtree** (`Quadtree.sw`): regions with one count stay whole; a claim
  covering a whole region adds 1 without visiting its inches.
- **Tiles** (`Tiles.sw`): rectangles that don't overlap, each with one
  count; a new claim cuts the tiles it lands on (`Rect.minus`).
- **Sweep line** (`Sweep.sw`, part 1): strips between claim edges, and a
  one-dimensional sweep down each strip.
- **Pairwise** (`Rect.sw`, part 2): every claim against every other with
  `Rect.overlaps`, which compares edges, not inches.

Work after start-up, native builds on Matt's machine: pairwise 0.02 s,
sweep 0.07 s, quadtree 0.17 s, array 0.19 s, tiles 0.46 s, map 1.24 s
(measured under load; the map version was 2.69 s before SW-5164).

Proved (`Proofs/`), against one spec (`Spec/Spec.sw`: `coveredBy`,
`Overlapping`, `Intact`, which reuse the program's `Rect.contains`): part 1
for the map, array, quadtree and sweep versions (`part1Correct`,
`part1ArrayCorrect`, `part1QuadtreeCorrect`, `part1SweepCorrect`: the
answer is the length of a list of the inches within two or more claims,
each once, and any two such lists are the same length), and part 2 sound
and complete for the map, array, quadtree and pairwise versions. The tiles
version and the parser aren't proved. The community survey is in
[docs/comparisons/aoc-2018-day03-community.md](../docs/comparisons/aoc-2018-day03-community.md).

### Bugs the proofs found

- **The sweep put ends before starts at the same place,** to keep touching
  claims apart. They never needed it (length only grows between places),
  and it broke a claim with no height: its end came first, `0 - 1` on `Nat`
  is 0, and the depth stayed one too high. Three claims overlapping nowhere
  gave 2. Starts now come first, so `depth - 1` is always exact.
- **The quadtree stopped growing at 64 levels,** so claims past `2 ^ 64`
  were partly ignored. It now uses `Nat.ceilLog2` (SW-5227, asked for by
  this day).

Both have regression tests. Neither shows on real inputs.

### Friction, and what became of it

- **A proof can't name a program's clause lambda:** each `match | … => …`
  becomes its own hidden helper, so the pairwise test and the sweep's strip
  were pulled out as named functions (`isApart`, `strip`). Design note
  under way (SW-5213).
- **Building an `&&` fact needed `Both a (Both b (Both c d))`,** though a
  tuple took it apart. A tuple now builds it too (SW-5214).
- **Comparing `Point`s through `Ord.byKey` built pairs on every
  comparison,** over half of the map version's time (SW-5164, done;
  `Map` rebalancing is SW-5183).
- **Lemmas proved here moved into std:** `Map.getOrSome` (SW-5210),
  `List.countTwoPlaces` and `List.otherPlace` (SW-5211), `List.rangesShare`
  (SW-5212), the sweep's counting, sum and sorted-list lemmas (SW-5221,
  SW-5222) and `Nat.bitLength`/`Nat.ceilLog2` (SW-5227). The day uses them.
- **Proof friction**, filed: a `match` inside a lambda argument gets the
  wrong motive (SW-5220); or-patterns across several scrutinees (SW-5148,
  again); a `.fst` on an `∧` proof should suggest `.left` (SW-1593);
  comparison lambdas in an untyped `let` come out as `Prop` (SW-5215,
  D3816). Sent but not yet filed when this was written: `%` computed away
  before `rewrite` can find it, `algebra` seeing through a `let`, the
  audit's vacuity warning on easy membership hypotheses (`claimInside`
  carries one), and impossible arms not removed for record-literal
  corners.
- **General lemmas proved locally,** not yet in std: a `getOr` lemma for
  `Array.modify`, the converse of `List.countPositive`, and `lastSome`.
