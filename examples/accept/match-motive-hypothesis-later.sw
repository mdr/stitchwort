-- Pairs with accept/match-motive-hypothesis-annotated.sw: the same `match`,
-- with the hypothesis `q`'s type an ordinary unknown until the later
-- argument `x.pf` fixes it. The occurrence test can't find `1` in an
-- unknown, so the `match` waits for it (D2090), then copies `q` with the
-- proof `byComputing` in its type taken out as a variable, as the annotated
-- one does. The reject twin, reject/match-motive-hypothesis-later.sw, has
-- data in its place.

import Std (List)

def one (m: Nat) (p: m = 1): Bool → Nat
  | True => m
  | False => 0

type Box (b: Bool) = { pf: one 1 byComputing b = 1 }

def apply [a: Prop] (f: a → Nat) (v: a): Nat := f v

def later (b: Bool) (x: Box b): Nat := apply (q => match List.length [1] with | Succ k => k) x.pf
