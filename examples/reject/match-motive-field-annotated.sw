-- expect-error: E-MATCH-MOTIVE
-- Pairs with reject/match-motive-field-later.sw, with `r` annotated, and
-- with accept/match-motive-field-annotated.sw, which has a proof where this
-- has data (`Two`, a `Tagged 2`): data is never taken out as a variable.

import Std (List)

type P = { x: Nat }

type Tagged: Nat → Type = | Two: Tagged 2

def two (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

-- Generalising `length [r.x, r.x]` (which is 2) makes `q`'s type ill-formed.
def annotated (b: Bool) (q: two 2 Two b = 2) (p: P): Nat :=
  apply
    ((r: P) =>
      match List.length [r.x, r.x] with
        | Zero => 0
        | Succ k => k)
    p
