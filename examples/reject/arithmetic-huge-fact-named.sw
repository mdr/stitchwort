-- expect-error: E-ARITHMETIC
-- The goal fails without the fact with the huge number: the note names it
-- (SW-3831).
import Std (Nat)

theorem needed ∀ (n: Nat) (big: n < Nat.pow 2 2098) (small: 3 ≤ n): n ≤ Nat.pow 2 90 := arithmetic
