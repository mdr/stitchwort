-- expect-error: E-MATCH-MOTIVE
-- Pairs with accept/match-bad-motive.sw, with data where that has a proof:
-- `Two` is a `Tagged 2`, and data is never taken out as a variable.

import Std (List)

type Tagged: Nat → Type = | Two: Tagged 2

def two (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

-- Generalising `length [1, 1]` (which is 2) makes `q`'s type ill-formed.
def bad (b: Bool) (q: two (List.length [1, 1]) Two b = 2): Nat := match List.length [1, 1] with
  | Zero => 0
  | Succ k => k
