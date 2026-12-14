-- expect-error: E-MATCH-MOTIVE
-- Pairs with reject/match-motive-param-later.sw, with `r` annotated, and
-- with accept/match-motive-param-annotated.sw, which has a proof where this
-- has data (`One`, a `Tagged 1`): data is never taken out as a variable.

import Std (List)

type P = { x: Nat }

type Tagged: Nat → Type = | One: Tagged 1

def one (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

-- Generalising `length [r]` (which is 1) makes `q`'s type ill-formed.
def annotated (b: Bool) (q: one 1 One b = 1) (p: P): Nat :=
  apply
    ((r: P) =>
      match List.length [r] with
        | Zero => 0
        | Succ k => k)
    p
