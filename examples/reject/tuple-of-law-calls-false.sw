-- expect-error: E-ARITHMETIC
-- The second item's case for 0 is false.
import Std (Nat)

theorem steps ∀ (p: Nat → Prop) (n: Nat) (both: p 0 ∧ (∀ (k: Nat) => p k → p (Succ k))): p n := match n with
  | 0 => both.left
  | Succ k => both.right k (steps p k both)

theorem inTuple ∀ (n: Nat): (n ≤ 5 → n ≤ 6) ∧ (n ≤ 5 → 1 ≤ n) := (
  steps (n => n ≤ 5 → n ≤ 6) n (h => arithmetic, k before h => arithmetic),
  steps (n => n ≤ 5 → 1 ≤ n) n (h => arithmetic, k before h => arithmetic)
)
