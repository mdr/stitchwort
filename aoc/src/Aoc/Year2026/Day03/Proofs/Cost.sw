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

theorem negAtMost ∀ (a: Int): Int.neg.time a ≤ 1 := match a with
  | Int.OfNat Zero => byComputing
  | Int.OfNat (Succ n) => byComputing
  | Int.NegSucc n => byComputing

theorem subNatNatFromAtMost ∀ (m n diff: Nat): Int.subNatNatFrom.time m n diff ≤ 4 := match diff with
  | Zero => byComputing
  | Succ k => byComputing

theorem addAtMost ∀ (a b: Int): Int.add.time a b ≤ 7 := match a, b with
  | Int.OfNat m, Int.OfNat n => byComputing
  | Int.OfNat m, Int.NegSucc n => arithmetic [subNatNatFromAtMost m (Succ n) (Succ n - m)]
  | Int.NegSucc m, Int.OfNat n => arithmetic [subNatNatFromAtMost n (Succ m) (Succ m - n)]
  | Int.NegSucc m, Int.NegSucc n => byComputing

theorem mulAtMost ∀ (a b: Int): Int.mul.time a b ≤ 7 := match a, b with
  | Int.OfNat m, Int.OfNat n => byComputing
  | Int.OfNat m, Int.NegSucc n => arithmetic [negAtMost (Int.OfNat (m * Succ n))]
  | Int.NegSucc m, Int.OfNat n => arithmetic [negAtMost (Int.OfNat (Succ m * n))]
  | Int.NegSucc m, Int.NegSucc n => byComputing

theorem minusAtMost ∀ (a b: Location): Coords.minus.time a b ≤ 23 :=
  arithmetic [negAtMost b.x, negAtMost b.y, addAtMost a.x (-b.x), addAtMost a.y (-b.y)]

theorem plusAtMost ∀ (a b: Location): Coords.plus.time a b ≤ 19 := arithmetic [addAtMost a.x b.x, addAtMost a.y b.y]

theorem turnRightAtMost ∀ (a: Location): Coords.turnRight.time a ≤ 40 :=
  let up := Frame.up [frame := YDown.instFrame]
  arithmetic [mulAtMost up a.y, mulAtMost up a.x, negAtMost (up * a.x), addAtMost 0 (-(up * a.x))]

theorem pairsTimeIs ∀ (xs: List a): List.pairs.time xs = (xs.length + 1) * (xs.length + 1) := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let n := rest.length
    let mapped := List.mapTimeConstant rest (y => (x, y)) 0
    let joined := List.appendTimeIs (rest.map (y => (x, y))) rest.pairs
    let same := List.lengthMap rest (y => (x, y))
    let square: (n + 1 + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + 2 * n + 3 := algebra
    arithmetic [pairsTimeIs rest, mapped, joined, same, square]

theorem succIfAtMost ∀ (n: Nat) (b: Bool): Nat.succIf.time n b ≤ 3 := cases b

theorem countTimeAtMost ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    List.count.time xs p pTime ≤ (k + 4) * xs.length + 2 :=
  let fold :=
    List.foldLeftTimeAtMost xs 0 (n x => Nat.succIf n (p x)) (n x => pTime x + Nat.succIf.time n (p x)) (k + 3) (n x =>
      arithmetic [most x, succIfAtMost n (p x)])
  arithmetic [fold]

theorem pairsQuadratic: List.pairs.time ∈ O (n * n) where n := xs.length := Cost.ofLe _ _ 3 1 (xs =>
  let n := xs.length
  let square: (n + 1) * (n + 1) = n * n + 2 * n + 1 := algebra
  arithmetic [pairsTimeIs xs, square, Cost.leSquare n])

--| What comparing two locations costs: the derived order compares `x`, then
--| `y`. Source can't name the derived comparison's time, so this has the
--| same body, and the two agree by computing (docs/syntax.md, "Declared
--| times").
def locationCompareCost (a b: Location): Nat :=
  Int.compare.time a.x b.x
    + Int.compare.time a.y b.y
    + Std.Ordering.andThen.time (a.x.compare b.x) (a.y.compare b.y)
    + 2

theorem intCompareAtMost ∀ (a b: Int): Int.compare.time a b ≤ 4 := match a, b with
  | Int.OfNat m, Int.OfNat n => arithmetic [Nat.compareTimeAtMost m n]
  | Int.OfNat m, Int.NegSucc n => byComputing
  | Int.NegSucc m, Int.OfNat n => byComputing
  | Int.NegSucc m, Int.NegSucc n => arithmetic [Nat.compareTimeAtMost n m]

theorem andThenAtMost ∀ (first second: Std.Ordering): Std.Ordering.andThen.time first second ≤ 1 := cases first

theorem locationCompareAtMost ∀ (a b: Location): locationCompareCost a b ≤ 11 :=
  arithmetic [intCompareAtMost a.x b.x, intCompareAtMost a.y b.y, andThenAtMost (a.x.compare b.x) (a.y.compare b.y)]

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

--| An `if` (and so `&&`, which is one) costs one call and the branch taken.
theorem ifThenElseTimeAtMost ∀ [a: Type] (cond: Bool) (ifTrue ifFalse: Unit → a)
    (trueTime falseTime: Unit → Nat) (most: Nat)
    (mostTrue: trueTime () ≤ most)
    (mostFalse: falseTime () ≤ most):
    Bool.ifThenElse.time cond ifTrue ifFalse trueTime falseTime ≤ most + 1 :=
  match cond with
    | True => arithmetic [mostTrue]
    | False => arithmetic [mostFalse]

--| Proof idea: the exact count ([`completesSquareTimeIs`]) with each part's
--| bound: the corner arithmetic is constant, and each lookup is
--| [`lookupAtMost`], the second through [`ifThenElseTimeAtMost`].
theorem completesSquareAtMost ∀ (forest: Forest) (topLeft topRight: Location):
    Forest.completesSquare.time forest topLeft topRight ≤ 26 * (3 * log2 (forest.trees.size + 1) + 3) + 121 :=
  let down := (topRight.minus topLeft).turnRight
  let second := lookupAtMost forest.trees (topRight + down)
  let rest :=
    ifThenElseTimeAtMost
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
--| ([`pairsTimeIs`], [`countTimeAtMost`]); `finish` leaves the count's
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
    pred pTime t eq most => arithmetic [eq, countTimeAtMost trees.pairs pred pTime each most, pairsTimeIs trees]
  finish _ _ (Forest.countSquares.time forest canBeTopRight canBeTopRightTime) byComputing (pair =>
    let found := completesSquareAtMost forest pair.fst pair.snd
    let rest :=
      ifThenElseTimeAtMost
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
  let fewPairs: trees.pairs.length ≤ n * n := arithmetic [List.lengthPairsDouble trees]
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
    fewPairs
    (fromTreesAtMost trees)
    (countSquaresAtMost (Forest.fromTrees trees) canBeTopRight canBeTopRightTime testCost cheap)

--| Part 1's test, `==` on two `Int`s.
theorem intEqualAtMost ∀ (a b: Int): Int.decEq.time a b ≤ 2 := match a, b with
  | Int.OfNat m, Int.OfNat n => byComputing
  | Int.OfNat m, Int.NegSucc n => byComputing
  | Int.NegSucc m, Int.OfNat n => byComputing
  | Int.NegSucc m, Int.NegSucc n => byComputing

--| Part 2's test, `>` on two `Int`s.
theorem intLessAtMost ∀ (a b: Int): Int.less.time a b ≤ 2 := match a, b with
  | Int.OfNat m, Int.OfNat n => byComputing
  | Int.OfNat m, Int.NegSucc n => byComputing
  | Int.NegSucc m, Int.OfNat n => byComputing
  | Int.NegSucc m, Int.NegSucc n => byComputing

theorem part1AtMost ∀ (trees: List Location):
    solvePart1.time trees ≤ 575 * (trees.length * trees.length * (trees.length.log2 + 1)) + 15 :=
  let sameRow := (topLeft candidate: Location) => candidate.y == topLeft.y
  let sameRowTime := (topLeft candidate: Location) => Int.decEq.time candidate.y topLeft.y + 2
  let shape: solvePart1.time trees
    = Forest.fromTrees.time trees + Forest.countSquares.time (Forest.fromTrees trees) sameRow sameRowTime + 1 :=
    byComputing
  let counted := countFromTreesAtMost trees sameRow sameRowTime 4 (topLeft candidate =>
    arithmetic [intEqualAtMost candidate.y topLeft.y])
  arithmetic [shape, counted]

theorem part2AtMost ∀ (trees: List Location):
    solvePart2.time trees ≤ 575 * (trees.length * trees.length * (trees.length.log2 + 1)) + 15 :=
  let toTheRight := (topLeft candidate: Location) => candidate.x > topLeft.x
  let toTheRightTime := (topLeft candidate: Location) => Int.less.time topLeft.x candidate.x + 2
  let shape: solvePart2.time trees
    = Forest.fromTrees.time trees + Forest.countSquares.time (Forest.fromTrees trees) toTheRight toTheRightTime + 1 :=
    byComputing
  let counted := countFromTreesAtMost trees toTheRight toTheRightTime 4 (topLeft candidate =>
    arithmetic [intLessAtMost topLeft.x candidate.x])
  arithmetic [shape, counted]

--| A bound `n * n * (n.log2 + 1)` is a bound `n * n * n.log2`: the `+ 1` only
--| guards the sizes 0 and 1, where `log2` is 0 ([`Nat.squareLog2SuccLe`]).
theorem squareLogOfSucc ∀ [s: Type] (size t: s → Nat)
    (h: Cost.O (x => size x * size x * (log2 (size x) + 1)) t):
    Cost.O (x => size x * size x * log2 (size x)) t :=
  Cost.trans _ _ _ h (Cost.ofLe _ _ 2 1 (x => arithmetic [Nat.squareLog2SuccLe (size x)]))

theorem part1Bound: solvePart1.time ∈ O (n * n * log2 n) where n := trees.length :=
  squareLogOfSucc _ _ (Cost.ofLe _ _ 575 15 (trees => part1AtMost trees))

theorem part2Bound: solvePart2.time ∈ O (n * n * log2 n) where n := trees.length :=
  squareLogOfSucc _ _ (Cost.ofLe _ _ 575 15 (trees => part2AtMost trees))
