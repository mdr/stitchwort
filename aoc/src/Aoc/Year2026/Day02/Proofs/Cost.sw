--| Day 2's time bounds (docs/proposals/aoc-2026-bounds.md): how long each
--| step of the robot's program takes, in the program's length `n` (its
--| instructions) and the input's length `m` (its characters).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Std (Char, Cost, Effect, Fail, Function, List, Nat, Pair, Text)
import Std.Cost (O)
import Std.Nat (log2)

theorem distanceToAtMost ∀ (here target: Color): distanceTo.time here target ≤ 8 := cases here, target

theorem distanceToConstant: distanceTo.time ∈ O (1) :=
  Cost.ofLe _ _ 1 8 (args => arithmetic [distanceToAtMost args.fst args.snd])

--| One move of the program (`distanceTo` through `uncurry`) takes at most 11 calls.
theorem moveAtMost ∀ (here target: Color):
    Function.uncurry.time distanceTo (MkPair here target) (h t => distanceTo.time h t) ≤ 11 :=
  cases here, target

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

theorem part1Linear: solvePart1.time ∈ O (n) where n := program.length :=
  Cost.ofLe _ _ 15 6 (program => part1AtMost program)

theorem backAtMost ∀ (c: Color): Color.backFromRed.time c ≤ 8 := cases c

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

theorem furthestFirstBound: furthestFirst.time ∈ O (n * log2 n) where n := program.length :=
  Cost.ofLe _ _ 352 182 (program =>
    let regroup: 176 * program.length * (program.length.log2 + 1)
      = 176 * (program.length * (program.length.log2 + 1)) :=
      algebra
    arithmetic [furthestFirstAtMost program, regroup, Nat.mulLog2SuccLe program.length])

--| The six colours take one call; anything else builds the failure message.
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

--| Proof idea: it trims the input, takes its characters and maps `fromLetter`
--| over them, up to the first failure; trimming takes linear time and never
--| lengthens the text, and each letter costs at most 100 calls.
theorem parseProgramAtMost ∀ (input: Text): parseProgram.time input ≤ 165 * input.length + 170 :=
  let trimmed := Text.trimTimeLe input
  let size := Text.lengthTrim input
  let mapped := List.mapFailTimeAtMost input.trim.chars Color.fromLetter Color.fromLetter.time 100 fromLetterAtMost
  arithmetic [trimmed, size, mapped]

theorem parseProgramLinear: parseProgram.time ∈ O (m) where m := input.length :=
  Cost.ofLe _ _ 165 170 (input => parseProgramAtMost input)

theorem furthestFirstLength ∀ (program: Program): (furthestFirst program).length = program.length :=
  List.permLength (furthestFirst program) program (List.sortOnPerm program .backFromRed)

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

theorem part2Bound: Cost.O (program => program.length * log2 program.length) solvePart2.time :=
  Cost.ofLe _ _ 398 212 (program => arithmetic [part2AtMost program, Nat.mulLog2SuccLe program.length])

--| The day's work without its printing (`main` reads and prints, so it has no
--| time function): parse the program, then both parts.
def solve (input: Text): {Fail} (Nat, Nat) :=
  let program := parseProgram input
  (solvePart1 program, solvePart2 program)

--| The factor is written last: `arithmetic` takes literal factors on the
--| left only up to 1000.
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

theorem dayBound: solve.time ∈ O (m * log2 m) where m := input.length :=
  Cost.ofLe _ _ 758 575 (input => arithmetic [solveAtMost input, Nat.mulLog2SuccLe input.length])
