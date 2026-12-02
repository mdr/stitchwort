--| Day 2's time bounds (docs/proposals/aoc-2026-bounds.md): how long each
--| step of the robot's program takes, in the program's length `n` (its
--| instructions) and the input's length `m` (its characters).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Std (Char, Cost, Effect, Fail, Function, List, Nat, Pair, Text)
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

--| `Color.backFromRed` takes at most 8 calls, whichever colour it is given.
theorem backAtMost ∀ (c: Color): Color.backFromRed.time c ≤ 8 := cases c

--| `furthestFirst` takes at most `176 * n * (n.log2 + 1) + 6` calls.
--|
--| Proof idea: it is `sortOn` by `backFromRed`, whose key costs at most 8
--| calls and whose comparison at most 4 ([`List.sortOnTimeAtMost`]).
theorem furthestFirstAtMost ∀ (program: Program):
    furthestFirst.time program ≤ 176 * program.length * (program.length.log2 + 1) + 6 :=
  let sorted :=
    List.sortOnTimeAtMost program Color.backFromRed
      (color => Color.backFromRed.time color)
      (x y => Nat.compare.time x y)
      8
      3
      backAtMost
      Nat.compareTimeAtMost
  arithmetic [sorted]

--| `furthestFirst`, the sort by `backFromRed`, is O(n log n).
theorem furthestFirstBound: furthestFirst.time ∈ O (n * (n.log2 + 1)) where n := program.length :=
  Cost.ofLe _ _ 176 6 (program =>
    let regroup: 176 * program.length * (program.length.log2 + 1)
      = 176 * (program.length * (program.length.log2 + 1)) :=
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
  let regroup176: 176 * program.length * (program.length.log2 + 1)
    = 176 * (program.length * (program.length.log2 + 1)) :=
    algebra
  let sorted: furthestFirst.time program ≤ 176 * (program.length * (program.length.log2 + 1)) + 6 :=
    arithmetic [furthestFirstAtMost program, regroup176]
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

--| The day's work without its printing (`main` reads and prints, so it has no
--| time function): parse the program, then both parts.
def solve (input: Text): {Fail} (Nat, Nat) :=
  let program := parseProgram input
  (solvePart1 program, solvePart2 program)

--| `solve` takes at most `m * (m.log2 + 1) * 379 + 196` calls on `m`
--| characters (the factor is written last: `arithmetic` takes literal
--| factors on the left only up to 1000).
--|
--| Proof idea: parsing is linear ([`parseProgramAtMost`]); if it finishes, it
--| gives one instruction a letter ([`List.lengthMapFail`]), so at most `m`
--| of them, and each part is O(n log n) in them ([`part1AtMost`],
--| [`part2AtMost`]), which grows with `n` ([`Nat.mulLog2Mono`]).
theorem solveAtMost ∀ (input: Text): solve.time input ≤ input.length * (input.length.log2 + 1) * 379 + 196 :=
  let m := input.length
  let letters := input.trim.chars
  let bound := (n: Nat) => 214 * (n * (n.log2 + 1)) + 25
  let grows: ∀ (i j: Nat) => i ≤ j → bound i ≤ bound j := i j le => arithmetic [Nat.mulLog2Mono i j le]
  let finish: ∀ (done: Program → Nat) (t p x: Nat) => t
    = 1 + (p + Effect.foldComp done (o rest => 0) (parseProgram input))
    → p ≤ 165 * m + 170
    → (∀ (program: Program) => done program ≤ bound (program.length + 0))
    → bound letters.length ≤ 214 * x + 25
    → m * 1 ≤ x
    → t ≤ x * 379 + 196 :=
    done t p x eq parsed most up linear =>
      let solved :=
        Effect.foldCompStopAtMostBy done
          (.length + 0)
          bound
          letters.length
          (parseProgram input)
          grows
          most
          (List.lengthMapFail letters _ 0)
      arithmetic [eq, parsed, solved, up, linear]
  finish _
    (solve.time input)
    (parseProgram.time input)
    (m * (m.log2 + 1))
    byComputing
    (parseProgramAtMost input)
    (program =>
      let n := program.length
      let linear: n * 1 ≤ n * (n.log2 + 1) := Cost.mulLe n 1 (n.log2 + 1) (arithmetic)
      arithmetic [part1AtMost program, part2AtMost program, linear])
    (arithmetic [Nat.mulLog2Mono letters.length m (Text.lengthTrim input)])
    (Cost.mulLe m 1 (m.log2 + 1) (arithmetic))

--| The whole day, parsing then both parts, is O(m log m) in the input's
--| length.
theorem dayBound: solve.time ∈ O (m * (m.log2 + 1)) where m := input.length :=
  Cost.ofLe _ _ 379 196 (input => arithmetic [solveAtMost input])
