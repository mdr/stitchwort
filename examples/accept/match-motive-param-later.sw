-- Pairs with accept/match-motive-param-annotated.sw: the same `match`, with
-- the lambda parameter `r`'s type an ordinary unknown until the later
-- argument `p` fixes it. The scrutinee holds that unknown; the `match`
-- waits for it (D2090), then takes the proof `byComputing` in `q`'s type
-- out as a variable, as the annotated one does. The reject twin,
-- reject/match-motive-param-later.sw, has data in its place.

import Std (List)

type P = { x: Nat }

def one (m: Nat) (p: m = 1): Bool → Nat
  | True => m
  | False => 0

def apply (f: a → Nat) (v: a): Nat := f v

def later (b: Bool) (q: one 1 byComputing b = 1) (p: P): Nat := apply (r => match List.length [r] with | Succ k => k) p
