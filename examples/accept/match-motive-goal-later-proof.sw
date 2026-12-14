-- A generalising `match` whose expected type is an unknown that only its
-- alternatives fix (`apply2`'s `c`), with a proof in a copied hypothesis's
-- type that generalising `length [n]` (which is 1) would leave ill-typed:
-- `byComputing` is taken out as a variable of type `s = 1`
-- (docs/proposals/match-generalise-proofs.md). The reject twin,
-- reject/match-motive-goal-later.sw, has data in its place.

import Std (List)

def one (m: Nat) (p: m = 1): Bool → Nat
  | True => m
  | False => 0

def apply2 (f: a → c) (v: a): c := f v

def later (b: Bool) (q: one 1 byComputing b = 1) (n: Nat): Nat :=
  apply2 (r => match List.length [n] with | Succ k => k) n

test "the proof taken out" := later (b := True) byComputing (n := 5) == 0
