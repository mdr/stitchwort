--| Part 2 is correct: `solvePart2` walks the one rearrangement of the
--| program that the Elves' trick allows (`part2Correct`). Sorting by
--| `backFromRed` keeps every instruction (`List.sortOnPerm`), and from a
--| colour, those further back from red are nearer, so the sorted order is
--| furthest-first (`sortedFurthest`); and as every colour is a different
--| distance from a waypoint, no other order is furthest-first too
--| (`furthestUnique`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (Eq, List, Nat, Ord)

--| Walking a colour's distance from a waypoint reaches that colour.
theorem reachesTarget ∀ (here target: Color): (waypointsAfter here).at (walkedDistance here target - 1) = target :=
  cases here, target

--| From one waypoint, different colours are different distances away: the
--| distance says which waypoint the robot reaches (`reachesTarget`).
theorem walkedDistanceInjective ∀ (here a b: Color) (same: walkedDistance here a = walkedDistance here b): a = b :=
  rewrite <- reachesTarget here a, same then reachesTarget here b

--| The bag holds the instructions in `remaining`: as many of each colour,
--| From a waypoint, a colour as far back from red or further is a whole
--| run away, less how many colours further back it is.
theorem distanceBackFromRed ∀ (here target: Color)
    (behind: here.backFromRed ≤ target.backFromRed):
    walkedDistance here target = Color.count - (target.backFromRed - here.backFromRed) :=
  cases here, target

--| Colours in order of `backFromRed`, none of them before `here`, are in
--| furthest-first order from it.
theorem sortedFurthest ∀ (here: Color) (arranged: Program)
    (sorted: List.Sorted (x y => x.backFromRed <= y.backFromRed) arranged)
    (behind: ∀ (color ∈ arranged) => here.backFromRed ≤ color.backFromRed):
    Furthest here arranged :=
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
      let farthest: ∀ (other ∈ rest) => walkedDistance here other ≤ walkedDistance here next := other later =>
        rewrite distanceBackFromRed here other (arithmetic [nextBehind, after other later]),
            distanceBackFromRed here next nextBehind then
          arithmetic [after other later]
      (farthest, sortedFurthest next rest restSorted after)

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
  sortedFurthest Red (furthestFirst program) (furthestFirstSorted program) (_ _ => arithmetic)
)

--| Two furthest-first orders of the same instructions are the same order:
--| each first instruction goes at least as far as the other's, so they go
--| equally far, and so are the same colour (`walkedDistanceInjective`).
theorem furthestUnique ∀ (here: Color) (a b: Program)
    (same: List.Perm a b)
    (aFurthest: Furthest here a)
    (bFurthest: Furthest here b):
    a = b :=
  match a, b with
    | [], [] => byComputing
    | [], [_, .._] => arithmetic [List.permLength _ _ same]
    | [_, .._], [] => arithmetic [List.permLength _ _ same]
    | [x, ..xs], [y, ..ys] =>
      let (xFar, xsFurthest) := aFurthest
      let (yFar, ysFurthest) := bFurthest
      let xNear: walkedDistance here x ≤ walkedDistance here y := match List.memPerm _ _ same x (Inl byComputing) with
        | Inl first => rewrite first then arithmetic
        | Inr later => yFar x later
      let yNear: walkedDistance here y ≤ walkedDistance here x :=
        match List.memPerm _ _ (List.permSym _ _ same) y (Inl byComputing) with
          | Inl first => rewrite first then arithmetic
          | Inr later => xFar y later
      let heads: x = y := walkedDistanceInjective here x y (arithmetic [xNear, yNear])
      let tails: List.Perm xs ys := p => rewrite heads at same then arithmetic [same p]
      rewrite heads, furthestUnique y xs ys tails (rewrite heads at xsFurthest) ysFurthest

--| Part 2 is correct: whichever order the Elves' trick gives, `solvePart2`
--| is the distance the robot walks following it.
theorem part2Correct ∀ (program arranged: Program)
    (rearranged: Rearranged program arranged):
    solvePart2 program = walked Red arranged :=
  let (ours, oursFurthest) := furthestFirstRearranged program
  let (theirs, theirsFurthest) := rearranged
  let same :=
    furthestUnique Red
      (furthestFirst program)
      arranged
      (List.permTrans _ _ _ ours (List.permSym _ _ theirs))
      oursFurthest
      theirsFurthest
  rewrite <- same then part1Correct (furthestFirst program)
