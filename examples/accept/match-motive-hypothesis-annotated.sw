-- Pairs with accept/match-motive-hypothesis-later.sw, with `q` annotated.
-- Generalising `length [1]` (which is 1) takes the proof `byComputing` in
-- `q`'s type out as a variable of type `s = 1`
-- (docs/proposals/match-generalise-proofs.md). The reject twin,
-- reject/match-motive-hypothesis-annotated.sw, has data in its place.

import Std (List)

def one (m: Nat) (p: m = 1): Bool → Nat
  | True => m
  | False => 0

type Box (b: Bool) = { pf: one 1 byComputing b = 1 }

def apply [a: Prop] (f: a → Nat) (v: a): Nat := f v

def annotated (b: Bool) (x: Box b): Nat :=
  apply ((q: one 1 byComputing b = 1) => match List.length [1] with | Succ k => k) x.pf
