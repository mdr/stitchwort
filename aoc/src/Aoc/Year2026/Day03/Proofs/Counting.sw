--| The program counts each square once: the pairs of trees it keeps are
--| exactly the top edges of the squares with a tree at every corner, and a
--| square has one top edge.

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Common (Coords, YDown, coordsExt)
import Aoc.Year2026.Day03 (..)
import Aoc.Year2026.Day03.Spec (..)
import Std (Bool, Eq, List, Nat, Set, Void)

theorem comesBeforeOneWay ∀ (earlier later: Location)
    (before: ComesBefore earlier later)
    (after: ComesBefore later earlier):
    Void :=
  cases

--| A top edge runs from the earlier tree to the later one.
theorem topEdgeComesBefore ∀ (topLeft topRight: Location)
    (isTop: IsTopEdge (topRight.minus topLeft)):
    ComesBefore topLeft topRight :=
  if level: topRight.y = topLeft.y then Inr (arithmetic, arithmetic) else Inl (arithmetic)

--| With trees at both ends of its top edge, `completesSquare` says the
--| whole square stands on trees: the two locations it looks up are the
--| square's other two corners, since `turnRight` with `y` growing down is
--| the quarter turn `cornersFrom` makes.
theorem completesSquareReads ∀ (trees: List Location) (topLeft topRight: Location)
    (leftTree: topLeft ∈ trees)
    (rightTree: topRight ∈ trees):
    (Forest.fromTrees trees).completesSquare topLeft topRight = True
      ↔ AllTrees (at => at ∈ trees) (cornersFrom topLeft (topRight.minus topLeft)) :=
  let top := topRight.minus topLeft
  let down := top.turnRight
  {
    forward = completes =>
      let (bottomLeft, bottomRight) := completes.read
      here corner =>
        match (memCorners topLeft top here).forward corner with
          | Inl (sameX, sameY) => rewrite coordsExt here topLeft sameX sameY then leftTree
          | Inr (Inl (sameX, sameY)) => rewrite coordsExt here topRight (arithmetic) (arithmetic) then rightTree
          | Inr (Inr (Inl (sameX, sameY))) =>
            rewrite coordsExt here (topRight + down) (arithmetic) (arithmetic) then
              (Set.containsFromListIff trees _).forward bottomRight
          | Inr (Inr (Inr (sameX, sameY))) =>
            rewrite coordsExt here (topLeft + down) (arithmetic) (arithmetic) then
              (Set.containsFromListIff trees _).forward bottomLeft,
    backward = allTrees =>
      let bottomLeft: topLeft + down ∈ trees :=
        allTrees (topLeft + down) ((memCorners topLeft top _).backward (Inr (Inr (Inr (arithmetic, arithmetic)))))
      let bottomRight: topRight + down ∈ trees :=
        allTrees (topRight + down) ((memCorners topLeft top _).backward (Inr (Inr (Inl (arithmetic, arithmetic)))))
      ((Set.containsFromListIff trees _).backward bottomLeft, (Set.containsFromListIff trees _).backward bottomRight)
  }

--| The square whose top edge runs from the first tree of a pair to the
--| second.
def squareOf (pair: (Location, Location)): Set Location := cornersFrom pair.fst (pair.snd.minus pair.fst)

--| The test `countSquares` puts to each pair of trees.
def isCounted (trees: List Location) (canBeTopRight: Location → Location → Bool) (pair: (Location, Location)): Bool :=
  canBeTopRight pair.fst pair.snd && (Forest.fromTrees trees).completesSquare pair.fst pair.snd

--| The square of each pair of trees that `countSquares` counts.
def countedSquares (trees: List Location) (canBeTopRight: Location → Location → Bool): List (Set Location) :=
  trees.pairs.filter (isCounted trees canBeTopRight) |> .map squareOf

theorem countSquaresLength ∀ (trees: List Location) (canBeTopRight: Location → Location → Bool):
    (Forest.fromTrees trees).countSquares canBeTopRight = (countedSquares trees canBeTopRight).length :=
  rewrite List.lengthMap (trees.pairs.filter (isCounted trees canBeTopRight)) squareOf,
      List.lengthFilter trees.pairs (isCounted trees canBeTopRight) then
    List.countCongMem trees.pairs _ (isCounted trees canBeTopRight) (pair member =>
      match pair with | (topLeft, topRight) => byComputing)

--| `canBeTopRight` picks out, of the pairs in reading order, those whose
--| edge is a top edge that `allowed` accepts.
def PicksTopEdges (canBeTopRight: Location → Location → Bool) (allowed: Location → Prop): Prop :=
  ∀ (topLeft topRight: Location) => ComesBefore topLeft topRight
    → (canBeTopRight topLeft topRight = True ↔ IsTopEdge (topRight.minus topLeft) ∧ allowed (topRight.minus topLeft))

--| The pairs counted are the top edges, among those allowed, of squares
--| standing on trees: `pairs` of a list in reading order gives each two
--| trees with the earlier first (`memPairsOrdered`), which a top edge's
--| ends are.
theorem countedPair ∀ (trees: List Location)
    (ordered: InReadingOrder trees)
    (canBeTopRight: Location → Location → Bool) (allowed: Location → Prop)
    (picks: PicksTopEdges canBeTopRight allowed) (topLeft topRight: Location):
    (topLeft, topRight) ∈ trees.pairs.filter (isCounted trees canBeTopRight)
      ↔ IsTopEdge (topRight.minus topLeft)
        ∧ allowed (topRight.minus topLeft)
        ∧ AllTrees (at => at ∈ trees) (squareOf (topLeft, topRight)) :=
  let top := topRight.minus topLeft
  let inPairs := memPairsOrdered ComesBefore trees ordered comesBeforeOneWay topLeft topRight
  {
    forward = member =>
      let (paired, kept) := List.memFilter trees.pairs (isCounted trees canBeTopRight) member
      let (leftTree, rightTree, before) := inPairs.forward paired
      let (canBe, completes) := kept.read
      let (isTop, isAllowed) := (picks topLeft topRight before).forward canBe
      (isTop, isAllowed, (completesSquareReads trees topLeft topRight leftTree rightTree).forward completes),
    backward = ((isTop, isAllowed, allTrees)) =>
      let leftTree: topLeft ∈ trees :=
        allTrees topLeft ((memCorners topLeft top topLeft).backward (Inl (byComputing, byComputing)))
      let rightTree: topRight ∈ trees :=
        allTrees topRight ((memCorners topLeft top topRight).backward (Inr (Inl (arithmetic, arithmetic))))
      let before := topEdgeComesBefore topLeft topRight isTop
      List.memFilterIntro trees.pairs (isCounted trees canBeTopRight) (inPairs.backward (leftTree, rightTree, before)) (
        (picks topLeft topRight before).backward (isTop, isAllowed),
        (completesSquareReads trees topLeft topRight leftTree rightTree).backward allTrees
      )
  }

--| `corners` is a square with a top edge that `allowed` accepts.
def HasTopEdge (allowed: Location → Prop) (corners: Set Location): Prop :=
  ∃ (topLeft top: Location) => IsTopEdge top ∧ allowed top ∧ corners = cornersFrom topLeft top

--| `canBeTopRight` finds the squares of one shape (any square, or only the
--| grid-aligned ones): it picks out the top edges that `allowed` accepts,
--| and the squares of that shape are the ones with such a top edge.
type Finds (canBeTopRight: Location → Location → Bool) (shape: Set Location → Prop) (allowed: Location → Prop): Prop = {
  picks: PicksTopEdges canBeTopRight allowed,
  topEdged: ∀ (corners: Set Location) => shape corners ↔ HasTopEdge allowed corners
}

--| The squares counted are those of the shape that stand on trees: each
--| is the square of a counted pair, whose edge is an allowed top edge
--| (`countedPair`).
theorem memCountedSquares ∀ (trees: List Location)
    (ordered: InReadingOrder trees)
    [canBeTopRight: Location → Location → Bool] [shape: Set Location → Prop] [allowed: Location → Prop]
    (finds: Finds canBeTopRight shape allowed) (corners: Set Location):
    corners ∈ countedSquares trees canBeTopRight ↔ shape corners ∧ AllTrees (at => at ∈ trees) corners :=
  let { picks, topEdged } := finds
  {
    forward = member =>
      match List.memMapElim squareOf corners _ member with
        | ((topLeft, topRight), counted, same) =>
          let (isTop, isAllowed, allTrees) :=
            (countedPair trees ordered canBeTopRight allowed picks topLeft topRight).forward counted
          rewrite <- same then
            ((topEdged _).backward (topLeft, topRight.minus topLeft, isTop, isAllowed, byComputing), allTrees),
    backward = ((isShape, allTrees)) =>
      let (topLeft, top, isTop, isAllowed, same) := (topEdged corners).forward isShape
      let topRight := topLeft + top
      let sameEdge: topRight.minus topLeft = top := coordsExt _ _ (arithmetic) (arithmetic)
      let sameSquare: squareOf (topLeft, topRight) = corners :=
        Eq.trans (Eq.cong (cornersFrom topLeft) sameEdge) same.flipped
      let counted: (topLeft, topRight) ∈ trees.pairs.filter (isCounted trees canBeTopRight) :=
        (countedPair trees ordered canBeTopRight allowed picks topLeft topRight).backward (
          rewrite sameEdge then isTop,
          rewrite sameEdge then isAllowed,
          rewrite sameSquare then allTrees
        )
      rewrite <- sameSquare then List.memMap _ (topLeft, topRight) counted squareOf
  }

--| No square is counted twice: two counted pairs with the same square are
--| both its one top edge (`topEdgeUnique`).
theorem distinctCountedSquares ∀ (trees: List Location)
    (ordered: InReadingOrder trees)
    [canBeTopRight: Location → Location → Bool] [allowed: Location → Prop]
    (picks: PicksTopEdges canBeTopRight allowed):
    List.Distinct (countedSquares trees canBeTopRight) :=
  let distinctTrees := distinctOfPairwise ComesBefore trees ordered comesBeforeOneWay
  List.distinctMapOn squareOf _
    (List.distinctFilter trees.pairs (isCounted trees canBeTopRight) (distinctPairs trees distinctTrees))
    (pair other counted otherCounted same =>
      match pair, other with
        | (topLeft, topRight), (otherTopLeft, otherTopRight) =>
          let (isTop, _, _) := (countedPair trees ordered canBeTopRight allowed picks topLeft topRight).forward counted
          let (otherIsTop, _, _) :=
            (countedPair trees ordered canBeTopRight allowed picks otherTopLeft otherTopRight).forward otherCounted
          let (sameStart, sameEdge) :=
            topEdgeUnique topLeft
              (topRight.minus topLeft)
              otherTopLeft
              (otherTopRight.minus otherTopLeft)
              isTop
              otherIsTop
              same
          let startX := Eq.cong Coords.x sameStart
          let startY := Eq.cong Coords.y sameStart
          let edgeX := Eq.cong Coords.x sameEdge
          let edgeY := Eq.cong Coords.y sameEdge
          let sameEnd: topRight = otherTopRight := coordsExt _ _ (arithmetic) (arithmetic)
          rewrite sameStart, sameEnd)

--| `countSquares` gives the number of squares of the shape standing on
--| trees: the squares it counts are those, each once, so the list of them
--| and the set's own list hold the same squares without repeats, and are
--| as long as each other.
theorem countSquaresCorrect ∀ (trees: List Location)
    (ordered: InReadingOrder trees)
    [canBeTopRight: Location → Location → Bool] [shape: Set Location → Prop] [allowed: Location → Prop]
    (finds: Finds canBeTopRight shape allowed) (squares: Set (Set Location))
    (exactly: ∀ (corners: Set Location) => corners ∈ squares ↔ shape corners ∧ AllTrees (at => at ∈ trees) corners):
    (Forest.fromTrees trees).countSquares canBeTopRight = squares.size :=
  let counted := countedSquares trees canBeTopRight
  let isCounted := memCountedSquares trees ordered finds
  let same: List.Perm counted squares.toList :=
    List.permOfSameMembers counted squares.toList
      (distinctCountedSquares trees ordered finds.picks)
      (Set.toListDistinct squares)
      (corners member =>
        (Set.memToList squares corners).backward ((exactly corners).backward ((isCounted corners).forward member)))
      (corners member =>
        (isCounted corners).backward ((exactly corners).forward ((Set.memToList squares corners).forward member)))
  calc (Forest.fromTrees trees).countSquares canBeTopRight
    _ = counted.length := countSquaresLength trees canBeTopRight
    _ = squares.toList.length := List.permLength _ _ same
    _ = squares.size := (Set.sizeToList squares).flipped

--| Those squares make a set.
theorem countedSquaresExist ∀ (trees: List Location)
    (ordered: InReadingOrder trees)
    [canBeTopRight: Location → Location → Bool] [shape: Set Location → Prop] [allowed: Location → Prop]
    (finds: Finds canBeTopRight shape allowed):
    ∃ (squares: Set (Set Location)) => ∀ (corners: Set Location) => corners ∈ squares
      ↔ shape corners ∧ AllTrees (at => at ∈ trees) corners :=
  let counted := countedSquares trees canBeTopRight
  let isCounted := memCountedSquares trees ordered finds
  (
    counted.toSet,
    corners =>
      {
        forward = member => (isCounted corners).forward ((Set.containsFromListIff counted corners).forward member),
        backward = square => (Set.containsFromListIff counted corners).backward ((isCounted corners).backward square)
      }
  )

-- The two parts

--| Part 2 accepts every top edge.
def AnyEdge (edge: Location): Prop := Unit

--| Part 1 accepts only the level top edges.
def IsLevel (edge: Location): Prop := edge.y = 0

theorem topEdgeNonZero ∀ (top: Location) (isTop: IsTopEdge top): top ≠ Coords.zero := isZero =>
  let noStep := Eq.cong Coords.x isZero
  arithmetic

--| Part 2's test finds every square: a tree later in reading order and
--| strictly to the right is along a top edge.
theorem strictlyRightFinds: Finds (topLeft topRightCandidate => topRightCandidate.x > topLeft.x) IsSquare AnyEdge := {
  picks = topLeft topRight before => { forward = right => ((arithmetic, cases), ()), backward = top => arithmetic },
  topEdged = corners =>
    {
      forward = ((start, edge, nonZero, same)) =>
        let (topLeft, top, isTop, _, sameSquare) := topEdgeExists start edge nonZero
        (topLeft, top, isTop, (), Eq.trans same sameSquare.flipped),
      backward = ((topLeft, top, isTop, _, same)) => (topLeft, top, topEdgeNonZero top isTop, same)
    }
}

--| Part 1's test finds the grid-aligned squares: a tree later in reading
--| order and on the same row is along a level top edge.
theorem levelFinds: Finds (topLeft topRightCandidate => topRightCandidate.y == topLeft.y) IsGridAligned IsLevel := {
  picks = topLeft topRight before =>
    { forward = level => ((cases, arithmetic), arithmetic), backward = top => arithmetic },
  topEdged = corners =>
    {
      forward = ((start, edge, nonZero, aligned, same)) =>
        let (topLeft, top, isTop, level, sameSquare) := topEdgeExists start edge nonZero
        (topLeft, top, isTop, level aligned, Eq.trans same sameSquare.flipped),
      backward = ((topLeft, top, isTop, level, same)) => (topLeft, top, topEdgeNonZero top isTop, Inr level, same)
    }
}
