namespace Probe.Main

import Std (Bool, Nat)

def pick (c: Bool) (k: Nat): Nat := match c with
  | True => k
  | False => k + 1

-- Fails on main and on lane/SW-5661: `h2`'s `u k` is read first, `lem _`
-- then gives `u (pick ?c k)`, and `?c` is solved as `True` only afterwards.
theorem viaHypothesis ∀ (u: Nat → Nat) (w: Bool → Nat) (k: Nat)
    (lem: ∀ (c: Bool) => u (pick c k) ≤ w c)
    (h2: 7 ≤ u k):
    7 ≤ w True :=
  arithmetic [lem _, h2]

-- Passes on both.
theorem control ∀ (u: Nat → Nat) (w: Bool → Nat) (k: Nat)
    (lem: ∀ (c: Bool) => u (pick c k) ≤ w c)
    (h2: 7 ≤ u k):
    7 ≤ w True :=
  arithmetic [lem True, h2]
