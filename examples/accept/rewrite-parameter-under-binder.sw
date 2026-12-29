-- SW-8354: a rule about `run`, a parameter, rewrites inside a function that is
-- under another binder.

import Std (List, Nat)

theorem byParameter ∀ (run: Nat → Nat)
    (h: ∀ (x: Nat) => run x = x)
    (xs: List Nat) (q: (Nat → List Nat) → Prop) (k: q (y => List.map xs (x => x))):
    q (y => List.map xs (x => run x)) :=
  rewrite h then k
