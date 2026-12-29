-- A law whose conclusion is an implication, given its cases as a tuple: as a
-- whole proof, given its hypothesis, and as one item of a tuple, the lambdas in
-- its cases know their types either way (SW-7982).
import Std (Nat)

theorem steps ∀ (p: Nat → Prop) (n: Nat) (both: p 0 ∧ (∀ (k: Nat) => p k → p (Succ k))): p n := match n with
  | 0 => both.left
  | Succ k => both.right k (steps p k both)

theorem alone ∀ (n: Nat): n ≤ 5 → n ≤ 6 := steps (n => n ≤ 5 → n ≤ 6) n (h => arithmetic, k before h => arithmetic)

theorem given ∀ (n: Nat) (small: n ≤ 5): n ≤ 6 :=
  steps (n => n ≤ 5 → n ≤ 6) n (h => arithmetic, k before h => arithmetic) small

theorem inTuple ∀ (n: Nat): (n ≤ 5 → n ≤ 6) ∧ (n ≤ 5 → n ≤ 7) := (
  steps (n => n ≤ 5 → n ≤ 6) n (h => arithmetic, k before h => arithmetic),
  steps (n => n ≤ 5 → n ≤ 7) n (h => arithmetic, k before h => arithmetic)
)
