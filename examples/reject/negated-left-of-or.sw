-- expect-error: E-AUTO-STUCK
-- The right side of `!(a) || b` knows only that `!(a)` is false, a double
-- negation `auto` doesn't read as `a`. The message says to write the left
-- side as the opposite test, `i >= xs.length` (SW-7691).
import Std (List, Nat)

def negated (xs: List Nat) (i x: Nat): Bool := !(i < xs.length) || xs.getLt i == x
