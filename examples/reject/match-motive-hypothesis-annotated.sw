-- expect-error: E-MATCH-MOTIVE
-- Pairs with reject/match-motive-hypothesis-later.sw, with `q` annotated,
-- and with accept/match-motive-hypothesis-annotated.sw, which has a proof
-- where this has data (`One`, a `Tagged 1`): data is never taken out as a
-- variable.

import Std (List)

type Tagged: Nat → Type = | One: Tagged 1

def one (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

type Box (b: Bool) = { pf: one 1 One b = 1 }

def apply [a: Prop] (f: a → Nat) (v: a): Nat := f v

-- Generalising `length [1]` (which is 1) makes `q`'s type ill-formed.
def annotated (b: Bool) (x: Box b): Nat :=
  apply
    ((q: one 1 One b = 1) =>
      match List.length [1] with
        | Zero => 0
        | Succ k => k)
    x.pf
