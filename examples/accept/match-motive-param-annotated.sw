-- Pairs with accept/match-motive-param-later.sw, with `r` annotated.
-- Generalising `length [r]` (which is 1) takes the proof `byComputing` in
-- `q`'s type out as a variable of type `s = 1`
-- (docs/proposals/match-generalise-proofs.md). The reject twin,
-- reject/match-motive-param-annotated.sw, has data in its place.

import Std (List)

type P = { x: Nat }

def one (m: Nat) (p: m = 1): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

def annotated (b: Bool) (q: one 1 byComputing b = 1) (p: P): Nat :=
  apply ((r: P) => match List.length [r] with | Succ k => k) p
