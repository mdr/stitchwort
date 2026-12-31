-- expect-error: E-ALGEBRA
-- `algebra` does a truncated subtraction only where the left side is the right
-- side plus something, as in `(a + b) - a`: this `a - b` stays an atom.
import Std (Nat)

theorem subAdd ∀ (a b: Nat): (a - b) + b = a := algebra
