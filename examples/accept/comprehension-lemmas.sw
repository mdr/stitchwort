-- The std lemmas for comprehensions (SW-5088): `List.memFlatMapMap` reads a
-- two-generator comprehension's membership, and `List.lengthFlatMapConst`
-- counts a rectangular one.
import Std (Eq, List, Nat, Pair)

def positions (height width: Nat): List (Pair Nat Nat) :=
  [for row in 0 ..< height, column in 0 ..< width => (row, column)]

theorem positionsMember ∀ (height width row column: Nat)
    (r: row < height)
    (c: column < width):
    (row, column) ∈ positions height width :=
  ((List.memFlatMapMap (0 ..< height) (row => 0 ..< width) (row column => (row, column)) (row, column)).backward
    (Witness row
      (Witness column
        (Both
          ((List.memRange row 0 height).backward (Both (Nat.zeroLe row) r))
          (Both ((List.memRange column 0 width).backward (Both (Nat.zeroLe column) c)) byComputing)))))

theorem positionsLength ∀ (height width: Nat): (positions height width).length = height * width :=
  Eq.trans
    (List.lengthFlatMapConst (0 ..< height) (row => (0 ..< width).map (column => (row, column))) width (row _ =>
      Eq.trans (List.lengthMap (0 ..< width) (column => (row, column))) (List.lengthRange 0 width)))
    (rewrite List.lengthRange 0 height)
