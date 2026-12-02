--| Part 2 in closed form, and the longest route. Every move is a full lap of
--| the colours, less how much further back from red it steps
--| (`moveShortfall`). Reaching a colour takes steps adding up to at least
--| how far back it is, in any order (`reachShortfall`); in the
--| furthest-first order the steps only go further back, so they add up to
--| no more than the furthest back (`sortedShortfall`). So the Elves' trick
--| falls short of full laps by exactly the furthest back (`part2Formula`),
--| and no order falls short by less (`part2Longest`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (List, Nat, Option, Void)

--| No move is longer than a full lap.
theorem moveAtMostLap ∀ (here target: Color): distanceTo here target ≤ Color.count := cases here, target

--| A move falls short of a full lap by at least how much further back from
--| red it steps.
theorem moveShortfall ∀ (here target: Color):
    distanceTo here target + (target.backFromRed - here.backFromRed) ≤ Color.count :=
  cases here, target

--| A program's moves are no longer than a full lap each.
theorem movesAtMostLaps ∀ (here: Color) (program: Program):
    [here, ..program].zipWithNext.sumBy distanceTo.uncurry ≤ Color.count * program.length :=
  match program with
    | [] => arithmetic
    | [next, ..rest] =>
      let later := movesAtMostLaps next rest
      rewrite List.sumByCons then arithmetic [moveAtMostLap here next, later]

--| Moving through a colour falls short of full laps by at least how much
--| further back from red it is than the start.
theorem reachShortfall ∀ (here: Color) (program: Program) (color: Color)
    (reached: color ∈ program):
    [here, ..program].zipWithNext.sumBy distanceTo.uncurry + (color.backFromRed - here.backFromRed)
      ≤ Color.count * program.length :=
  match program with
    | [next, ..rest] =>
      let first := moveShortfall here next
      match reached with
        | Inl same => rewrite List.sumByCons, <- same then arithmetic [first, movesAtMostLaps next rest]
        | Inr later => rewrite List.sumByCons then arithmetic [first, reachShortfall next rest color later]

--| In order of `backFromRed`, none of them before `here`, the moves fall
--| short of full laps by no more than how much further back than `here`
--| any bound on the colours is.
theorem sortedShortfall ∀ (here: Color) (arranged: Program) (furthest: Nat)
    (sorted: List.Sorted (x y => x.backFromRed <= y.backFromRed) arranged)
    (behind: ∀ (color ∈ arranged) => here.backFromRed ≤ color.backFromRed)
    (within: ∀ (color ∈ arranged) => color.backFromRed ≤ furthest)
    (hereWithin: here.backFromRed ≤ furthest):
    Color.count * arranged.length
      ≤ [here, ..arranged].zipWithNext.sumBy distanceTo.uncurry + (furthest - here.backFromRed) :=
  match arranged with
    | [] => arithmetic
    | [next, ..rest] =>
      let (_, restSorted) := sorted
      let after: ∀ (other ∈ rest) => next.backFromRed ≤ other.backFromRed := other later =>
        List.sortedHeadLe
          (x y => x.backFromRed <= y.backFromRed)
          (x y z a b => arithmetic [a, b])
          next
          other
          rest
          sorted
          later
      let nextBehind := behind next (Inl byComputing)
      let nextWithin := within next (Inl byComputing)
      let later :=
        sortedShortfall next rest furthest restSorted after (other inRest => within other (Inr inRest)) nextWithin
      rewrite List.sumByCons then arithmetic [distanceBackFromRed here next nextBehind, later, nextBehind, nextWithin]

--| No colour of the program is further back than its furthest back.
theorem furthestBound ∀ (program: Program) (color: Color)
    (member: color ∈ program):
    color.backFromRed ≤ (program.maximumOf .backFromRed).getOr 0 :=
  let mapped := List.memMap program color member .backFromRed
  rewrite List.maximumOfMap program .backFromRed then
    match found: (program.map .backFromRed).maximum with
      | Some most => (List.maximumSome _ most found).right color.backFromRed mapped
      | None => (List.maximumNone _ found color.backFromRed mapped).impossible

--| Any order holding the program's colours falls short of full laps by at
--| least the program's furthest back.
theorem orderShortfall ∀ (program arranged: Program)
    (holds: ∀ (color ∈ program) => color ∈ arranged):
    [Red, ..arranged].zipWithNext.sumBy distanceTo.uncurry + (program.maximumOf .backFromRed).getOr 0
      ≤ Color.count * arranged.length :=
  let redHome: Color.backFromRed Red = 0 := byComputing
  rewrite List.maximumOfMap program .backFromRed then
    match found: (program.map .backFromRed).maximum with
      | None => arithmetic [movesAtMostLaps Red arranged]
      | Some most =>
        let (member, _) := List.maximumSome _ most found
        let (color, inProgram, isMost) := List.memMapElim .backFromRed most program member
        rewrite <- isMost then arithmetic [reachShortfall Red arranged color (holds color inProgram), redHome]

--| Part 2 without sorting: a full lap for every instruction, less the
--| furthest any of them is back from red.
theorem part2Formula ∀ (program: Program):
    solvePart2 program = Color.count * program.length - (program.maximumOf .backFromRed).getOr 0 :=
  let arranged := furthestFirst program
  let perm: List.Perm arranged program := List.sortOnPerm program .backFromRed
  let unfolded: solvePart2 program = [Red, ..arranged].zipWithNext.sumBy distanceTo.uncurry := byComputing
  let atLeast := orderShortfall program arranged (color member => List.memPerm _ _ (List.permSym _ _ perm) color member)
  let atMost :=
    sortedShortfall Red arranged
      ((program.maximumOf .backFromRed).getOr 0)
      (furthestFirstSorted program)
      (_ _ => arithmetic)
      (color member => furthestBound program color (List.memPerm _ _ perm color member))
      arithmetic
  arithmetic [unfolded, atLeast, atMost, List.permLength _ _ perm]

--| No order of the program takes the robot further than the Elves' trick.
theorem part2Longest ∀ (program arranged: Program)
    (same: List.Perm arranged program):
    simulateRobot (position := 0) arranged ≤ solvePart2 program :=
  let unfolded: solvePart1 arranged = [Red, ..arranged].zipWithNext.sumBy distanceTo.uncurry := byComputing
  let short := orderShortfall program arranged (color member => List.memPerm _ _ (List.permSym _ _ same) color member)
  arithmetic [part1Correct arranged, part2Formula program, unfolded, short, List.permLength _ _ same]
