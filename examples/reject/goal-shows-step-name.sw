-- expect-error: E-REFL
-- Rewriting with a `decreasing` definition's `unfold` leaves its `%step`
-- helper in the goal, which takes the recursive function as an argument: an
-- error shows the definition's body, with the function in its place (SW-4274,
-- SW-4276).

import Std (Nat)

def half (n: Nat): Nat
    decreasing n
:=
  if h: n < 2 then 0 else half (n - 2) + 1

theorem halfZero ∀ (n: Nat): half n = 0 := rewrite half.unfold n
