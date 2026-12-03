--| Day 3's time bounds: both parts take O(n² log n) calls for `n` trees
--| ([`part1Bound`], [`part2Bound`]). Building the set of trees is O(n log n),
--| listing the pairs takes exactly `(n + 1) * (n + 1)` calls, and each of the
--| pairs, at most `n * n` of them, costs a cheap test, constant corner
--| arithmetic and two lookups in the set, O(log n) each.

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Year2026.Day03 (..)
import Aoc.Common (Coords, Frame, YDown)
import Std (Bool, Cost, Int, List, Nat, Set)
import Std.Cost (O)
import Std.Nat (log2)

theorem minusAtMost ∀ (a b: Location): Coords.minus.time a b ≤ 23 :=
  arithmetic [Int.negTimeIs b.x, Int.negTimeIs b.y, Int.addTimeAtMost a.x (-b.x), Int.addTimeAtMost a.y (-b.y)]

theorem plusAtMost ∀ (a b: Location): Coords.plus.time a b ≤ 19 :=
  arithmetic [Int.addTimeAtMost a.x b.x, Int.addTimeAtMost a.y b.y]

theorem turnRightAtMost ∀ (a: Location): Coords.turnRight.time a ≤ 40 :=
  let up := Frame.up [frame := YDown.instFrame]
  arithmetic [
    Int.mulTimeAtMost up a.y,
    Int.mulTimeAtMost up a.x,
    Int.negTimeIs (up * a.x),
    Int.addTimeAtMost 0 (-(up * a.x))
  ]

--| What comparing two locations costs: the derived order compares `x`, then
--| `y`. Source can't name the derived comparison's time, so this has the
--| same body, and the two agree by computing (docs/syntax.md, "Declared
--| times").
def locationCompareCost (a b: Location): Nat :=
  Int.compare.time a.x b.x
    + Int.compare.time a.y b.y
    + Std.Ordering.andThen.time (a.x.compare b.x) (a.y.compare b.y)
    + 2

theorem locationCompareAtMost ∀ (a b: Location): locationCompareCost a b ≤ 11 :=
  arithmetic [
    Int.compareTimeAtMost a.x b.x,
    Int.compareTimeAtMost a.y b.y,
    Std.Ordering.andThenTimeIs (a.x.compare b.x) (a.y.compare b.y)
  ]

--| One lookup in a set of trees: O(log n) for its `n` trees.
theorem lookupAtMost ∀ (trees: Set Location) (key: Location):
    Set.contains.time trees key locationCompareCost ≤ (3 * log2 (trees.size + 1) + 3) * 13 + 7 :=
  Set.containsTimeAtMost trees key locationCompareCost 11 (other => locationCompareAtMost key other)

--| The corner arithmetic, a lookup of the bottom left corner and, only if a
--| tree is there (`&&` stops at a `False`), a lookup of the bottom right.
theorem completesSquareTimeIs ∀ (forest: Forest) (topLeft topRight: Location):
    Forest.completesSquare.time forest topLeft topRight
      = Coords.minus.time topRight topLeft
        + Coords.turnRight.time (topRight.minus topLeft)
        + Coords.plus.time topLeft (topRight.minus topLeft).turnRight
        + Coords.plus.time topRight (topRight.minus topLeft).turnRight
        + Set.contains.time forest.trees (topLeft + (topRight.minus topLeft).turnRight) locationCompareCost
        + Bool.ifThenElse.time
          [a := Bool]
          (topLeft + (topRight.minus topLeft).turnRight ∈ forest.trees)
          (_ => topRight + (topRight.minus topLeft).turnRight ∈ forest.trees)
          (_ => False)
          (_ => Set.contains.time forest.trees (topRight + (topRight.minus topLeft).turnRight) locationCompareCost + 2)
          (_ => 0)
        + 3 :=
  arithmetic

--| Proof idea: the exact count ([`completesSquareTimeIs`]) with each part's
--| bound: the corner arithmetic is constant, and each lookup is
--| [`lookupAtMost`], the second through [`Bool.ifThenElseTimeAtMost`].
theorem completesSquareAtMost ∀ (forest: Forest) (topLeft topRight: Location):
    Forest.completesSquare.time forest topLeft topRight ≤ 26 * (3 * log2 (forest.trees.size + 1) + 3) + 121 :=
  let down := (topRight.minus topLeft).turnRight
  let second := lookupAtMost forest.trees (topRight + down)
  let rest :=
    Bool.ifThenElseTimeAtMost
      [a := Bool]
      (topLeft + down ∈ forest.trees)
      (_ => topRight + down ∈ forest.trees)
      (_ => False)
      (_ => Set.contains.time forest.trees (topRight + down) locationCompareCost + 2)
      (_ => 0)
      (13 * (3 * log2 (forest.trees.size + 1) + 3) + 9)
      (arithmetic [second])
      (arithmetic)
  arithmetic [
    completesSquareTimeIs forest topLeft topRight,
    minusAtMost topRight topLeft,
    turnRightAtMost (topRight.minus topLeft),
    plusAtMost topLeft down,
    plusAtMost topRight down,
    lookupAtMost forest.trees (topLeft + down),
    rest
  ]

--| Counting the squares of a forest whose test costs at most `testCost`: a
--| test and at most one `completesSquare` for each pair, after listing them.
--|
--| Proof idea: `countSquares` is `pairs` then `count`
--| ([`List.pairsTimeIs`], [`List.countTimeAtMost`]); `finish` leaves the count's
--| callback and its cost to be read off `countSquares.time` by computing.
theorem countSquaresAtMost ∀ (forest: Forest) (canBeTopRight: Location → Location → Bool)
    (canBeTopRightTime: Location → Location → Nat) (testCost: Nat)
    (cheap: ∀ (topLeft candidate: Location) => canBeTopRightTime topLeft candidate ≤ testCost):
    Forest.countSquares.time forest canBeTopRight canBeTopRightTime
      ≤ (26 * (3 * log2 (forest.trees.size + 1) + 3) + testCost + 128) * forest.treesInReadingOrder.pairs.length
        + (forest.treesInReadingOrder.length + 1) * (forest.treesInReadingOrder.length + 1)
        + 4 :=
  let trees := forest.treesInReadingOrder
  let each := 26 * (3 * log2 (forest.trees.size + 1) + 3) + testCost + 124
  let finish: ∀ (pred: (Location, Location) → Bool) (pTime: (Location, Location) → Nat) (t: Nat) => t
    = List.pairs.time trees + List.count.time trees.pairs pred pTime + 2
    → (∀ (pair: (Location, Location)) => pTime pair ≤ each)
    → t ≤ (each + 4) * trees.pairs.length + (trees.length + 1) * (trees.length + 1) + 4 :=
    pred pTime t eq most =>
      arithmetic [eq, List.countTimeAtMost trees.pairs pred pTime each most, List.pairsTimeIs trees]
  finish _ _ (Forest.countSquares.time forest canBeTopRight canBeTopRightTime) byComputing (pair =>
    let found := completesSquareAtMost forest pair.fst pair.snd
    let rest :=
      Bool.ifThenElseTimeAtMost
        (canBeTopRight pair.fst pair.snd)
        (_ => forest.completesSquare pair.fst pair.snd)
        (_ => False)
        (_ => Forest.completesSquare.time forest pair.fst pair.snd)
        (_ => 0)
        (26 * (3 * log2 (forest.trees.size + 1) + 3) + 121)
        found
        (arithmetic)
    arithmetic [cheap pair.fst pair.snd, rest])

--| The sum behind [`countFromTreesAtMost`], over plain numbers: `build` is
--| the set's cost and `count` the counting's, with `log` standing for
--| `n.log2 + 1` and the two `…Levels` for the logs in their bounds.
--|
--| Proof idea: every term is at most a multiple of `n * n * log`: `n` and
--| `n * n` are, since `log` is at least 1, and so are `pairs` times a cost
--| per pair of at most `284 * log + testCost`, and the `(n + 1) * (n + 1)`
--| of listing the pairs.
theorem squareLogTotal ∀ (n log listLevels setLevels pairs testCost build count: Nat)
    (logPositive: 1 ≤ log)
    (listLow: listLevels ≤ log)
    (setLow: setLevels ≤ log)
    (fewPairs: pairs ≤ n * n)
    (built: build ≤ (46 * (3 * listLevels + 3) + 8) * n + 9)
    (counted: count ≤ (26 * (3 * setLevels + 3) + testCost + 128) * pairs + (n + 1) * (n + 1) + 4):
    build + count ≤ (571 + testCost) * (n * n * log) + 14 :=
  let whole := n * n * log
  let each := 26 * (3 * setLevels + 3) + testCost + 128
  let square: n * n * 1 ≤ whole := Cost.mulLe (n * n) 1 log logPositive
  let line: n * log ≤ whole := Nat.leMulRight n (n * n) log (Cost.leSquare n)
  let building := Nat.leMulRight (46 * (3 * listLevels + 3) + 8) (284 * log) n (arithmetic [listLow, logPositive])
  let buildingIs: 284 * log * n = 284 * (n * log) := algebra
  let overPairs := Cost.mulLe each pairs (n * n) fewPairs
  let counting := Nat.leMulRight each (284 * log + testCost) (n * n) (arithmetic [setLow, logPositive])
  let countingIs: (284 * log + testCost) * (n * n) = 284 * whole + testCost * (n * n * 1) := algebra
  let tests := Cost.mulLe testCost (n * n * 1) whole square
  let listing: (n + 1) * (n + 1) = n * n * 1 + 2 * n + 1 := algebra
  let total: (571 + testCost) * whole = 571 * whole + testCost * whole := algebra
  arithmetic [
    square,
    line,
    building,
    buildingIs,
    overPairs,
    counting,
    countingIs,
    tests,
    listing,
    total,
    Cost.leSquare n,
    built,
    counted
  ]

--| Building the forest is building its set: O(n log n).
theorem fromTreesAtMost ∀ (trees: List Location):
    Forest.fromTrees.time trees ≤ (46 * (3 * log2 (trees.length + 1) + 3) + 8) * trees.length + 9 :=
  let levels := 3 * log2 (trees.length + 1) + 3
  let regroup: (levels * (11 + 35) + 8) * trees.length = (46 * levels + 8) * trees.length := algebra
  arithmetic [Set.fromListTimeAtMostLength trees locationCompareCost 11 locationCompareAtMost, regroup]

--| Building the forest and counting its squares with a test that costs at
--| most `testCost`: what both parts do.
--|
--| Proof idea: [`fromTreesAtMost`] and [`countSquaresAtMost`], added up by
--| [`squareLogTotal`]: the set has at most `n` trees ([`Set.sizeFromList`]),
--| so its lookups' logs are at most `n.log2 + 1`, and there are at most
--| `n * n` pairs.
theorem countFromTreesAtMost ∀ (trees: List Location) (canBeTopRight: Location → Location → Bool)
    (canBeTopRightTime: Location → Location → Nat) (testCost: Nat)
    (cheap: ∀ (topLeft candidate: Location) => canBeTopRightTime topLeft candidate ≤ testCost):
    Forest.fromTrees.time trees + Forest.countSquares.time (Forest.fromTrees trees) canBeTopRight canBeTopRightTime
      ≤ (571 + testCost) * (trees.length * trees.length * (trees.length.log2 + 1)) + 14 :=
  let n := trees.length
  let succLe: ∀ (m k: Nat) => m ≤ k → m + 1 ≤ k + 1 := m k h => arithmetic [h]
  let setLevels := Nat.log2Mono (trees.toSet.size + 1) (n + 1) (succLe trees.toSet.size n (Set.sizeFromList trees))
  squareLogTotal n
    (n.log2 + 1)
    (log2 (n + 1))
    (log2 (trees.toSet.size + 1))
    trees.pairs.length
    testCost
    (Forest.fromTrees.time trees)
    (Forest.countSquares.time (Forest.fromTrees trees) canBeTopRight canBeTopRightTime)
    (arithmetic)
    (Nat.log2Succ n)
    (arithmetic [setLevels, Nat.log2Succ n])
    (List.lengthPairsLe trees)
    (fromTreesAtMost trees)
    (countSquaresAtMost (Forest.fromTrees trees) canBeTopRight canBeTopRightTime testCost cheap)

theorem part1AtMost ∀ (trees: List Location):
    solvePart1.time trees ≤ 575 * (trees.length * trees.length * (trees.length.log2 + 1)) + 15 :=
  let sameRow := (topLeft candidate: Location) => candidate.y == topLeft.y
  let sameRowTime := (topLeft candidate: Location) => Int.decEq.time candidate.y topLeft.y + 2
  let shape: solvePart1.time trees
    = Forest.fromTrees.time trees + Forest.countSquares.time (Forest.fromTrees trees) sameRow sameRowTime + 1 :=
    byComputing
  let counted := countFromTreesAtMost trees sameRow sameRowTime 4 (topLeft candidate =>
    arithmetic [Int.decEqTimeAtMost candidate.y topLeft.y])
  arithmetic [shape, counted]

theorem part2AtMost ∀ (trees: List Location):
    solvePart2.time trees ≤ 575 * (trees.length * trees.length * (trees.length.log2 + 1)) + 15 :=
  let toTheRight := (topLeft candidate: Location) => candidate.x > topLeft.x
  let toTheRightTime := (topLeft candidate: Location) => Int.less.time topLeft.x candidate.x + 2
  let shape: solvePart2.time trees
    = Forest.fromTrees.time trees + Forest.countSquares.time (Forest.fromTrees trees) toTheRight toTheRightTime + 1 :=
    byComputing
  let counted := countFromTreesAtMost trees toTheRight toTheRightTime 4 (topLeft candidate =>
    arithmetic [Int.lessTimeAtMost topLeft.x candidate.x])
  arithmetic [shape, counted]

theorem part1Bound: solvePart1.time ∈ O (n * n * log2 n) where n := trees.length :=
  Cost.squareLogOfSucc _ _ (Cost.ofLe _ _ 575 15 (trees => part1AtMost trees))

theorem part2Bound: solvePart2.time ∈ O (n * n * log2 n) where n := trees.length :=
  Cost.squareLogOfSucc _ _ (Cost.ofLe _ _ 575 15 (trees => part2AtMost trees))
