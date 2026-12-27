-- `auto` closes `p ↔ p`, as it does an equation whose two sides are the
-- same, though it can't decide whether `p` holds.
import Std (List, Nat, auto)

theorem same ∀ (p: Prop): p ↔ p := auto

theorem stays ∀ (xs: List Nat) (x: Nat): 1 = 1 ∧ (x ∈ xs ↔ x ∈ xs) := auto

def twice (n: Nat): Nat := n + n

theorem unfolds ∀ (xs: List Nat) (n: Nat): twice n ∈ xs ↔ n + n ∈ xs := auto
