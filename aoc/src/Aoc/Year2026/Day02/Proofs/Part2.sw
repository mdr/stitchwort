--| Part 2 is correct: `solvePart2` gives where the robot ends up following
--| the one rearrangement of the program that the Elves' trick allows
--| (`part2Correct`). Sorting by `backFromRed` keeps every instruction
--| (`List.sortOnPerm`), and from a colour, those further back from red are
--| nearer, so the sorted order is furthest-first (`sortedFurthest`); and as
--| a move lands on the colour named, two moves from one waypoint that go
--| equally far are the same colour, so no other order is furthest-first too
--| (`furthestUnique`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (Eq, List, Nat, Ord)

--| From a colour, a colour as far back from red or further is a whole run
--| away, less how many colours further back it is.
theorem distanceBackFromRed ∀ (here target: Color)
    (behind: here.backFromRed ≤ target.backFromRed):
    distanceTo here target = Color.count - (target.backFromRed - here.backFromRed) :=
  cases here, target

--| Colours in order of `backFromRed`, none of them before the colour of the
--| robot's waypoint, are in furthest-first order from it.
theorem sortedFurthest ∀ (position: Nat) (arranged: Program)
    (sorted: List.Sorted (x y => x.backFromRed <= y.backFromRed) arranged)
    (behind: ∀ (color ∈ arranged) => (colorAt position).backFromRed ≤ color.backFromRed):
    Furthest position arranged :=
  match arranged with
    | [] => byComputing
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
      let (movedNext, landed) := moveFrom position next
      let farthest: ∀ (other ∈ rest) => nextOf position other ≤ nextOf position next := other later =>
        let (movedOther, _) := moveFrom position other
        rewrite movedOther,
            movedNext,
            distanceBackFromRed (colorAt position) other (arithmetic [nextBehind, after other later]),
            distanceBackFromRed (colorAt position) next nextBehind then
          arithmetic [after other later]
      (farthest, sortedFurthest (nextOf position next) rest restSorted (rewrite landed then after))

--| The program put furthest-first is in order of `backFromRed`.
theorem furthestFirstSorted ∀ (program: Program):
    List.Sorted (x y => x.backFromRed <= y.backFromRed) (furthestFirst program) :=
  List.sortedCong _ _
    (x y => Nat.compareLeq x.backFromRed y.backFromRed)
    (furthestFirst program)
    (List.sortBySorted
      (x y => Ord.compare x.backFromRed y.backFromRed)
      (x y => Ord.leTotal x.backFromRed y.backFromRed)
      program)

--| The program put furthest-first is one the Elves' trick allows.
theorem furthestFirstRearranged ∀ (program: Program): Rearranged program (furthestFirst program) := (
  List.sortOnPerm program .backFromRed,
  sortedFurthest (position := 0) (furthestFirst program) (furthestFirstSorted program) (_ _ => arithmetic)
)

--| Two furthest-first orders of the same instructions are the same order:
--| each first move goes at least as far as the other's, so they land on the
--| same waypoint, whose colour both name (`moveFrom`).
theorem furthestUnique ∀ (position: Nat) (a b: Program)
    (same: List.Perm a b)
    (aFurthest: Furthest position a)
    (bFurthest: Furthest position b):
    a = b :=
  match a, b with
    | [], [] => byComputing
    | [], [_, .._] => arithmetic [List.permLength _ _ same]
    | [_, .._], [] => arithmetic [List.permLength _ _ same]
    | [x, ..xs], [y, ..ys] =>
      let (xFar, xsFurthest) := aFurthest
      let (yFar, ysFurthest) := bFurthest
      let xNear: nextOf position x ≤ nextOf position y := match List.memPerm _ _ same x (Inl byComputing) with
        | Inl first => rewrite first then arithmetic
        | Inr later => yFar x later
      let yNear: nextOf position y ≤ nextOf position x :=
        match List.memPerm _ _ (List.permSym _ _ same) y (Inl byComputing) with
          | Inl first => rewrite first then arithmetic
          | Inr later => xFar y later
      let sameStop: nextOf position x = nextOf position y := arithmetic [xNear, yNear]
      let heads: x = y := calc x
        _ = colorAt (nextOf position x) := (moveFrom position x).right.flipped
        _ = colorAt (nextOf position y) := rewrite sameStop
        _ = y := (moveFrom position y).right
      let tails: List.Perm xs ys := p => rewrite heads at same then arithmetic [same p]
      rewrite heads, furthestUnique (nextOf position y) xs ys tails (rewrite heads at xsFurthest) ysFurthest

--| Part 2 is correct: whichever order the Elves' trick gives, `solvePart2`
--| is where the robot ends up following it.
theorem part2Correct ∀ (program arranged: Program)
    (rearranged: Rearranged program arranged):
    solvePart2 program = simulateRobot (position := 0) arranged :=
  let (ours, oursFurthest) := furthestFirstRearranged program
  let (theirs, theirsFurthest) := rearranged
  let same :=
    furthestUnique
      (position := 0)
      (furthestFirst program)
      arranged
      (List.permTrans _ _ _ ours (List.permSym _ _ theirs))
      oursFurthest
      theirsFurthest
  rewrite <- same then part1Correct (furthestFirst program)
