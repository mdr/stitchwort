-- SW-8253: a rule's premise is proved from what the arms above a catch-all
-- say, `1 ≤ n` here, where the `rewrite` fails without.

import Std (Nat)

theorem hypothesis ∀ (f: Nat → Nat) (conditional: ∀ (k: Nat) (h: 1 ≤ k) => f k = 8) (n: Nat): n = 0 ∨ f n + 1 = 9 :=
  match n with
    | 0 => Inl byComputing
    | _ => Inr (rewrite conditional)

theorem library ∀ (n: Nat): n = 0 ∨ n = 1 ∨ 2 + (n - 2) = n := match n with
  | 0 => Inl byComputing
  | 1 => Inr (Inl byComputing)
  | m => Inr (Inr (rewrite Nat.addSubCancel 2 m))
