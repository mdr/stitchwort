-- expect-error: E-ARITHMETIC
-- Only one of the two directions holds: the error says which one fails (SW-9435).
import Std (Nat)

theorem wrong ∀ (a b: Nat): a < b ↔ a <= b := arithmetic
