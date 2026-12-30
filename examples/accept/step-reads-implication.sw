-- The property that a theorem of your own proves of a number, read off the
-- statement expected, an implication too: every `n` in it is the number
-- (SW-9153).
import Std (Nat)

theorem step ∀ [p: Nat → Prop] (n: Nat) (zero: p 0) (next: ∀ (k: Nat) => p k → p (Succ k)): p n := match n with
  | 0 => zero
  | Succ k => next k (step k zero next)

theorem same ∀ [p: Nat → Prop] (n: Nat) (all: ∀ (m: Nat) => p m): p n := all n

theorem implication ∀ (n: Nat): n ≤ 5 → n ≤ 6 := step n (h => arithmetic) (k before h => arithmetic)

theorem inTuple ∀ (n: Nat): (n ≤ 5 → n ≤ 6) ∧ (n ≤ 5 → n ≤ 7) :=
  (step n (h => arithmetic) (k before h => arithmetic), step n (h => arithmetic) (k before h => arithmetic))

theorem comparison ∀ (n: Nat): n ≤ n + 6 := same n (m => arithmetic)
