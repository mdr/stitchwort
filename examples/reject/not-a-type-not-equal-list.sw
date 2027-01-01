-- expect-error: E-NOT-A-TYPE
-- The other side is a list, so the `Bool` that `!=` computes would be no
-- better there: the message says what the list is, and doesn't advise it
-- (SW-9326).
import Std (List, Nat)

theorem aList ∀ (x y: Nat) (xs: List Nat): (x != y) = xs := ?
