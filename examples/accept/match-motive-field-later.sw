-- Pairs with accept/match-motive-field-annotated.sw: the same `match`, with
-- `r`'s type fixed only by the later argument `p`. The scrutinee holds
-- `r.x`, which waits for `r`'s type; the `match` waits for it too (D2090),
-- then takes the proof `byComputing` in `q`'s type out as a variable, as
-- the annotated one does. The reject twin,
-- reject/match-motive-field-later.sw, has data in its place.

import Std (List)

type P = { x: Nat }

def two (m: Nat) (p: m = 2): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

def later (b: Bool) (q: two 2 byComputing b = 2) (p: P): Nat :=
  apply (r => match List.length [r.x, r.x] with | Succ k => k) p
