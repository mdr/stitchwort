--| Day 2's time bounds (docs/proposals/aoc-2026-bounds.md): how long each
--| step of the robot's program takes, in the program's length `n` (its
--| instructions) and the input's length `m` (its characters).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Std (Char, Cost, Function, List, Nat, Pair, Text)
import Std.Cost (O)

--| `distanceTo` takes at most 8 calls, whichever colours it is given.
theorem distanceToAtMost ∀ (here target: Color): distanceTo.time here target ≤ 8 := cases here, target

--| `distanceTo` takes constant time.
theorem distanceToConstant: distanceTo.time ∈ O (1) :=
  Cost.ofLe _ _ 1 8 (args => arithmetic [distanceToAtMost args.fst args.snd])

--| One move of the program (`distanceTo` through `uncurry`) takes at most 11 calls.
theorem moveAtMost ∀ (here target: Color):
    Function.uncurry.time distanceTo (MkPair here target) (h t => distanceTo.time h t) ≤ 11 :=
  cases here, target

--| `solvePart1` takes at most `15 * n + 6` calls.
theorem part1AtMost ∀ (program: Program): solvePart1.time program ≤ 15 * program.length + 6 :=
  let pairs := [Red, ..program].zipWithNext
  let walk := List.zipWithNextTimeLe [Red, ..program]
  let moves :=
    List.sumByTimeAtMost pairs distanceTo.uncurry
      (pair => Function.uncurry.time distanceTo pair (here target => distanceTo.time here target))
      (_ _ => 1)
      11
      1
      (pair => moveAtMost pair.fst pair.snd)
      (acc y => Nat.leRefl 1)
  let size := List.lengthZipWithNext [Red, ..program]
  arithmetic [walk, moves, size]

--| `solvePart1` is linear in the program's length.
theorem part1Linear: solvePart1.time ∈ O (n) where n := program.length :=
  Cost.ofLe _ _ 15 6 (program => part1AtMost program)

--| Comparing two numbers takes at most 4 calls: the test for equal, and for
--| less.
theorem compareAtMost ∀ (m n: Nat): Nat.compare.time m n ≤ 4 := match m.equal n with
  | True => byComputing
  | False =>
    match m <= n with
      | True => byComputing
      | False => byComputing

--| `Color.backFromRed` takes at most 8 calls, whichever colour it is given.
theorem backAtMost ∀ (c: Color): Color.backFromRed.time c ≤ 8 := cases c

--| `furthestFirst` takes at most `184 * n * (n.log2 + 1) + 6` calls.
--|
--| Proof idea: it is `sortOn` by `backFromRed`, whose key costs at most 8
--| calls and whose comparison at most 4 ([`List.sortOnTimeAtMost`]).
theorem furthestFirstAtMost ∀ (program: Program):
    furthestFirst.time program ≤ 184 * program.length * (program.length.log2 + 1) + 6 :=
  let sorted :=
    List.sortOnTimeAtMost program Color.backFromRed
      (color => Color.backFromRed.time color)
      (x y => Nat.compare.time x y)
      8
      4
      backAtMost
      compareAtMost
  arithmetic [sorted]

--| `furthestFirst`, the sort by `backFromRed`, is O(n log n).
theorem furthestFirstBound: furthestFirst.time ∈ O (n * (n.log2 + 1)) where n := program.length :=
  Cost.ofLe _ _ 184 6 (program =>
    let regroup: 184 * program.length * (program.length.log2 + 1)
      = 184 * (program.length * (program.length.log2 + 1)) :=
      algebra
    arithmetic [furthestFirstAtMost program, regroup])

--| Reading one letter takes at most 100 calls, whichever character it is:
--| the six colours one call, anything else the failure message's building.
theorem fromLetterAtMost ∀ (letter: Char): Color.fromLetter.time letter ≤ 100 := match letter with
  | MkChar code valid =>
    match code with
      | 98 => byComputing
      | 103 => byComputing
      | 111 => byComputing
      | 114 => byComputing
      | 118 => byComputing
      | 121 => byComputing
      | other => byComputing

--| `parseProgram` takes at most `165 * m + 170` calls on `m` characters.
--|
--| Proof idea: it trims the input, takes its characters and maps `fromLetter`
--| over them, up to the first failure; trimming takes linear time and never
--| lengthens the text, and each letter costs at most 100 calls.
theorem parseProgramAtMost ∀ (input: Text): parseProgram.time input ≤ 165 * input.length + 170 :=
  let trimmed := Text.trimTimeLe input
  let size := Text.lengthTrim input
  let mapped: List.map.failTime input.trim.chars Color.fromLetter Color.fromLetter.time
    ≤ (100 + 1) * input.trim.chars.length + 1 :=
    List.mapFailTimeAtMost input.trim.chars Color.fromLetter Color.fromLetter.time 100 fromLetterAtMost
  calc parseProgram.time input
    _ = 1
        + (Text.trim.time input
          + Text.chars.time input.trim
          + List.map.failTime input.trim.chars Color.fromLetter Color.fromLetter.time) := byComputing
    _ ≤ 165 * input.length + 170 := arithmetic [trimmed, size, mapped]

--| `parseProgram` is linear in the input's length.
theorem parseProgramLinear: parseProgram.time ∈ O (m) where m := input.length :=
  Cost.ofLe _ _ 165 170 (input => parseProgramAtMost input)

--| Sorting does not change how many instructions there are.
theorem furthestFirstLength ∀ (program: Program): (furthestFirst program).length = program.length :=
  List.permLength (furthestFirst program) program (List.sortOnPerm program .backFromRed)

--| `solvePart2` takes at most `199 * (n * (n.log2 + 1)) + 13` calls: the sort,
--| then part 1 on the sorted program, which is as long.
--|
--| Proof idea: `solvePart2` is `furthestFirst` then `solvePart1` plus one
--| call; each bound is known ([`furthestFirstAtMost`], [`part1AtMost`]), and
--| `n` is at most `n * (n.log2 + 1)`.
theorem part2AtMost ∀ (program: Program):
    solvePart2.time program ≤ 199 * (program.length * (program.length.log2 + 1)) + 13 :=
  let regroup184: 184 * program.length * (program.length.log2 + 1)
    = 184 * (program.length * (program.length.log2 + 1)) :=
    algebra
  let sorted: furthestFirst.time program ≤ 184 * (program.length * (program.length.log2 + 1)) + 6 :=
    arithmetic [furthestFirstAtMost program, regroup184]
  let walked := part1AtMost (furthestFirst program)
  let same := furthestFirstLength program
  let atLeast: program.length ≤ program.length * (program.length.log2 + 1) :=
    Nat.leMulPos program.length (program.length.log2 + 1) (arithmetic)
  calc solvePart2.time program
    _ = furthestFirst.time program + solvePart1.time (furthestFirst program) + 1 := byComputing
    _ ≤ 199 * (program.length * (program.length.log2 + 1)) + 13 := arithmetic [sorted, walked, same, atLeast]

--| Part 2 is O(n log n) in the program's length.
theorem part2Bound: Cost.O (program => program.length * (program.length.log2 + 1)) solvePart2.time :=
  Cost.ofLe _ _ 199 13 (program => part2AtMost program)
