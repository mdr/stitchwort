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
