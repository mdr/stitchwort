-- Pairs with accept/match-motive-field-later.sw, with `r` annotated.
-- Generalising `length [r.x, r.x]` (which is 2) takes the proof
-- `byComputing` in `q`'s type out as a variable of type `s = 2`
-- (docs/proposals/match-generalise-proofs.md). The reject twin,
-- reject/match-motive-field-annotated.sw, has data in its place.

import Std (List)

type P = { x: Nat }

def two (m: Nat) (p: m = 2): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

def annotated (b: Bool) (q: two 2 byComputing b = 2) (p: P): Nat :=
  apply ((r: P) => match List.length [r.x, r.x] with | Succ k => k) p
