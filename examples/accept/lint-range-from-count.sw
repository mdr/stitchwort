-- expect-warning: L-RANGE
-- A written `List.rangeFrom (b - a) a` is the range `a ..< b`: `List.range a b`
-- unfolds to it, so the fix writes a term convertible with the old one (not
-- the same term, unlike a written `List.range a b`). A count that is not the
-- end less the start, and the call in a statement, stay as written.
import Std (List, Nat)

def below (a b: Nat): List Nat := List.rangeFrom (b - a) a

def sized (xs: List Nat) (lo: Nat): List Nat := List.rangeFrom (xs.length - lo) lo

def plain (n: Nat): List Nat := List.rangeFrom n 0

def shifted (a b: Nat): List Nat := List.rangeFrom (b - a) (a + 1)

theorem belowIsRange ∀ (a b: Nat): below a b = a ..< b := byComputing

theorem statement ∀ (a b: Nat): List.rangeFrom (b - a) a = a ..< b := byComputing
