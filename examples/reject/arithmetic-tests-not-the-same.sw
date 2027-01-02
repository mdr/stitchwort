-- expect-error: E-ARITHMETIC
-- Two tests that aren't the same: the error says in which case (SW-9429).
import Std (Nat)

theorem wrong ∀ (a b c: Nat): (a <= b && b < c) = (a < b && b < c) := arithmetic

theorem wrongTurned ∀ (a b: Nat): False = (a <= b && b < 3) := arithmetic
