-- expect-error: E-MATCH-MOTIVE
-- A generalising `match` whose expected type is an unknown that only its
-- alternatives fix (`apply2`'s `c`). It can't wait for that, so its motive
-- is checked when its helper is lifted, once `c` is `Nat`: with every
-- variable it copied, `q`'s copy included, which the alternatives don't use
-- (D2090). Pairs with accept/match-motive-goal-later.sw, and with
-- accept/match-motive-goal-later-proof.sw, which has a proof where this has
-- data (`One`, a `Tagged 1`): data is never taken out as a variable.

import Std (List)

type Tagged: Nat → Type = | One: Tagged 1

def one (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

def apply2 (f: a → c) (v: a): c := f v

-- Generalising `length [n]` (which is 1) makes `q`'s type ill-formed.
def later (b: Bool) (q: one 1 One b = 1) (n: Nat): Nat :=
  apply2
    (r =>
      match List.length [n] with
        | Zero => 0
        | Succ k => k)
    n
