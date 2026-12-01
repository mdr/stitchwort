-- Ranges over `Int` (docs/proposals/ranges.md §7): `a ..< b` and `a ..= b`
-- with `Int` ends are `Int.range a b` and `Int.range a (b + 1)`, a
-- `List Int`, empty when the start is past the end.
import Std (Bool, Int, List)

def upTo (a b: Int): List Int := a ..< b
def through (a b: Int): List Int := a ..= b

test "values" := upTo (-2) 2 == [-2, -1, 0, 1] && through (-1) 1 == [-1, 0, 1]
test "empty" := upTo 3 (-3) == [] && through 1 0 == []
test "negative literal end" := (-3 ..< 0) == [-3, -2, -1]
test "length" := (upTo (-5) 5).length == 10

-- The lowering, written by hand: same term, so the same hash.
def upToByHand (a b: Int): List Int := Int.range a b

-- Membership, proved from the bounds and read as them by `arithmetic`.
theorem memOf ∀ (x a b: Int) (lo: a ≤ x) (hi: x ≤ b): x ∈ a ..= b := arithmetic
theorem memBounds ∀ (x a b: Int) (m: x ∈ a ..< b): a ≤ x ∧ x < b := arithmetic
theorem shifted ∀ (x a: Int) (m: x ∈ a - 1 ..= a + 1): x - a ≤ 1 := arithmetic

-- As a `Bool`, `x in a ..< b` is two comparisons.
def inside (x a b: Int): Bool := x in a ..< b
test "in" := inside (-1) (-3) 2 && !(inside 2 (-3) 2) && !(inside 0 (-3) (-1))

-- A box of `Int` coordinates, walked row by row.
type Coords = { x: Int, y: Int }
type Box = { low: Coords, high: Coords }

def Box.locations (box: Box): List Coords :=
  [for y in box.low.y ..= box.high.y, x in box.low.x ..= box.high.x => { x, y }]

test "box" :=
  let box: Box := { low = { x = -1, y = 0 }, high = { x = 0, y = 1 } }
  box.locations.map (c => (c.x, c.y)) == [(-1, 0), (0, 0), (-1, 1), (0, 1)]

def main(): {IO} () := IO.print "${upTo (-2) 3} ${through 2 1} ${inside 0 (-1) 1}"
