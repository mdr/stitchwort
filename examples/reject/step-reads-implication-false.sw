-- expect-error: E-ARITHMETIC
-- The property read off the statement is `m => m ≤ 5 → m ≤ 4`, which 5 hasn't
-- (SW-9153).
import Std (Nat)

theorem same ∀ [p: Nat → Prop] (n: Nat) (all: ∀ (m: Nat) => p m): p n := all n

theorem implication ∀ (n: Nat): n ≤ 5 → n ≤ 4 := same n (m h => arithmetic)
