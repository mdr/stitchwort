-- expect-error: E-AUTO-STUCK
-- `auto` proves `p ↔ p` because the sides are the same. These two aren't.
import Std (List, Nat, auto)

theorem more ∀ (xs: List Nat) (x: Nat): x ∈ xs ↔ x + 1 ∈ xs := auto
