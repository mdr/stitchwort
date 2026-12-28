-- A `match` whose scrutinee holds `acc`'s type, which nothing but its own
-- alternatives says: `g` is never applied. Once the body has failed for that,
-- the alternatives are asked for the type, and the `match` is checked with it
-- known (SW-929). `beside` has a hypothesis that the generalisation rewrites.

import Std (List)

def plus (a b: Nat): Nat := a + b

def alone (n: Nat): Nat :=
  let g := acc =>
    match List.length [acc] with
      | Zero => 0
      | Succ k => plus acc k
  n

def beside (q: List.length [1] = 1) (n: Nat): Nat :=
  let g := acc =>
    match List.length [acc] with
      | Zero => 0
      | Succ k => plus acc k
  n

test "the body is what follows" := alone 3 + beside byComputing 5 == 8
