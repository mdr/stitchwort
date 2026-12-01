-- A range's element type comes from what's expected: with an `Int` on the
-- other side of `∈` or `in`, or an expected `List Int`, numeral ends are
-- `Int`; otherwise a range of non-negative numerals is a `Nat` range.
import Std (Bool, Int, List, Nat)

theorem small ∀ (x: Int) (h: x ∈ 0 ..< 3): x < 3 := arithmetic
theorem smallThrough ∀ (x: Int) (h: x ∈ 1 ..= 3): 1 ≤ x ∧ x ≤ 3 := arithmetic

def inside (x: Int): Bool := x in 0 ..< 3
def insideThrough (x: Int): Bool := x ∈ 0 ..= 3
test "in" := inside 2 && !inside 3 && !inside (-1) && insideThrough 3

def zeroToThree: List Int := 0 ..< 3
test "expected list" := zeroToThree == [0, 1, 2]

-- Nat is unchanged.
def natRange: List Nat := 0 ..< 3
def natInside (n: Nat): Bool := n in 0 ..< 3
theorem natSmall ∀ (n: Nat) (h: n ∈ 0 ..< 3): n < 3 := arithmetic
test "nat" := natRange == [0, 1, 2] && natInside 2 && !natInside 3

-- A numeral end with an `Int` variable end.
def upTo (x n: Int): Bool := x in 0 ..< n
def fromVar (x a: Int): Bool := x in a ..< 3
test "mixed" :=
  upTo (x := 2) (n := 3) && !upTo (x := 3) (n := 3) && fromVar (x := 1) (a := -1) && !fromVar (x := 3) (a := -1)
