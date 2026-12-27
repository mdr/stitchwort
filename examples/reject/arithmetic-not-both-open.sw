-- expect-error: E-ARITHMETIC
-- `¬(p ∧ q)` is read as `¬p ∨ ¬q`, and the error is about the goal as it was
-- given, not about a side of that (SW-8752).
import Std (Nat)

theorem second ∀ (a b: Nat) (h: ¬(a < 5 ∧ b < 5)): 5 ≤ b := arithmetic
