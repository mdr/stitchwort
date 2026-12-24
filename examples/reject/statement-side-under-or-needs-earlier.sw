-- expect-error: E-AUTO-STUCK
-- A side of a statement that needs a side before it, where one of the
-- sides on the way is joined by an `∨`: the note offers only the
-- implication, since hypotheses of their own would say that every side
-- holds. Where every side is joined by `∧`, it still offers both (SW-7762).
import Std (List, Nat)

def needsEarlierFalse (xs: List Nat) (i x: Nat) (h: i >= xs.length ∨ (x < 3 ∧ xs.getLt i = x)): Nat := 0

def needsNearestUnderOr (xs: List Nat) (i x: Nat) (h: x < 3 ∨ (i < xs.length ∧ xs.getLt i = x)): Nat := 0

def allAnd (xs: List Nat) (i x: Nat) (h: i < xs.length ∧ x < 3 ∧ xs.getLt i = x): Nat := 0
