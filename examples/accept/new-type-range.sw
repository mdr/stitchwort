-- Ranges over a `new` type over `Nat` (docs/proposals/microtypes-2.md,
-- D3833): `a ..< b` and `a ..= b` are the `Nat` range of the `.value`s
-- mapped through the constructor, a `List Minute`; a comprehension over
-- one is a comprehension over that list.
import Std (Bool, Exists, List, Nat)

type Minute = new Nat
type Tick = new Nat with literals

def span (a b: Minute): List Minute := a ..< b
def through (a b: Minute): List Minute := a ..= b

-- The lowering, written by hand: same term, so the same hash.
def spanByHand (a b: Minute): List Minute := (a.value ..< b.value).map Minute

test "span" := span (Minute 2) (Minute 5) == [Minute 2, Minute 3, Minute 4]
test "through" := through (Minute 2) (Minute 4) == [Minute 2, Minute 3, Minute 4]
test "empty" := span (Minute 5) (Minute 2) == []
test "by hand" := span (Minute 1) (Minute 3) == spanByHand (Minute 1) (Minute 3)

-- A comprehension and a membership test over a range.
def nonZero (a b: Minute): List Minute := [for m in a ..< b, if m.value > 0 => m]
test "comprehension" := nonZero (Minute 0) (Minute 3) == [Minute 1, Minute 2]
def inside (m a b: Minute): Bool := m in a ..< b

test "in" := inside (Minute 3) (Minute 1) (Minute 5) && !(inside (Minute 7) (Minute 1) (Minute 5))

-- With `with literals` an end may be a literal.
def upTo (b: Tick): List Tick := 0 ..< b
test "literal start" := upTo (Tick 2) == [Tick 0, Tick 1]

-- Membership reads through `.value`, with std's range lemmas.
theorem memFrom ∀ (a b m: Minute) (h: m ∈ a ..< b): a ≤ m :=
  Exists.elim (List.memMapElim Minute m (a.value ..< b.value) h) (n both =>
    match List.memRangeBounds n a.value b.value both.left with | Both lo hi => rewrite <- both.right then lo)

theorem memOf ∀ (a b: Minute) (n: Nat) (lo: a.value ≤ n) (hi: n < b.value): Minute n ∈ a ..< b :=
  List.memMapIntro (a.value ..< b.value) n (List.memRangeOf n a.value b.value (Both lo hi)) Minute
