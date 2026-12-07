-- `.flipped` passes the expected type through, as `Eq.flipped (…)` does: a
-- `rewrite` before it finds its goal (`x = y`) from the flipped one (`y = x`).

import Std (Eq, Nat)

theorem fromRewrite ∀ (x y: Nat) (p: x = y): y = x := (rewrite p).flipped

theorem asPrefix ∀ (x y: Nat) (p: x = y): y = x := Eq.flipped (rewrite p)
