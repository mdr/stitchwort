-- expect-error: E-REFL
-- As examples/accept/rewrite-rule-after-later.sw, with a goal that is false:
-- making `p` after `q` leaves `b + 1 + (b + 3) = b + (b + 3)`.

import Std (Nat)

def twice (n: Nat): Nat := n + n

def four (n: Nat): Nat := twice n * 2

def also (n: Nat): Nat := twice n + 3

theorem wrong ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1): four a + also a = b + (b + 3) := rewrite p, q
