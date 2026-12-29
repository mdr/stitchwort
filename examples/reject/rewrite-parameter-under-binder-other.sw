-- expect-error: E-REWRITE-NOTHING
-- The function calls `other`, and the rule is about `run`.

import Std (List, Nat)

theorem wrong ∀ (run other: Nat → Nat)
    (h: ∀ (x: Nat) => run x = x)
    (xs: List Nat) (q: (Nat → List Nat) → Prop) (k: q (y => List.map xs (x => x))):
    q (y => List.map xs (x => other x)) :=
  rewrite h then k
