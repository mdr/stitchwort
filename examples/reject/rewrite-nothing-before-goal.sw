-- expect-error: E-REWRITE-NOTHING
-- A `?` checks against anything, so what follows a rewrite and has one says
-- nothing of whether the rewrite is needed: no advice to drop it.
import Std (Eq, Nat)

theorem rest ∀ (n m: Nat) (h: 2 = 3): n + m = m + n := rewrite h then ?

theorem inside ∀ (n m: Nat) (h: 2 = 3): n + m = m + n := rewrite h then Eq.trans (Nat.addComm n m) ?
