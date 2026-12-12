-- In a proof an `if` line is the case split even while its branch is still
-- a `?` (D4062): the goal is the proposition, with `h: n = 0`, and the
-- lines below have `h: ¬(n = 0)`.
import Std (Nat)

theorem zeroOrPositive ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then ?
  Inr arithmetic
