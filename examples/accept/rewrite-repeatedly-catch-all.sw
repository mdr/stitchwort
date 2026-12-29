-- expect-warning: L-REWRITE-UNUSED
-- `rewrite repeatedly` skips a rule whose premise isn't proved. What the arms
-- above a catch-all say isn't used for it: `conditional` would turn `f n` into
-- 8, and `closed` would no longer close the goal.
import Std (Nat, byDecision)

theorem stopsAtHypothesis ∀ (f g: Nat → Nat)
    (conditional: ∀ (k: Nat) (h: 1 ≤ k) => f k = 8)
    (plain: ∀ (k: Nat) => g k = 5) (n: Nat)
    (known: n ≠ 0 → f n + 5 = 20):
    n = 0 ∨ f n + g n = 20 :=
  match n with
    | 0 => Inl byComputing
    | _ =>
      let closed := known byDecision
      Inr (rewrite repeatedly [conditional, plain])
