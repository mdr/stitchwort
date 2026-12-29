-- expect-error: E-REWRITE-PREMISE
-- The arm above says `1 ≤ n`, and the rule needs `2 ≤ n`.

import Std (Nat)

theorem wrong ∀ (f: Nat → Nat) (conditional: ∀ (k: Nat) (h: 2 ≤ k) => f k = 8) (n: Nat): n = 0 ∨ f n + 1 = 9 :=
  match n with
    | 0 => Inl byComputing
    | _ => Inr (rewrite conditional)
