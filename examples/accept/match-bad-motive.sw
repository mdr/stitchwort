-- Generalising `length [1, 1]` (which is 2) would leave `byComputing` in
-- `q`'s copy proving `2 = 2` where `two` now wants `s = 2`, so the proof is
-- taken out as a variable of that type (docs/proposals/match-generalise-proofs.md).
-- Pairs with reject/match-bad-motive.sw, where the argument is data.

import Std (List)

def two (m: Nat) (p: m = 2): Bool → Nat
  | True => m
  | False => 0

def fine (b: Bool) (q: two (List.length [1, 1]) byComputing b = 2): Nat := match List.length [1, 1] with | Succ k => k

test "the proof taken out" := fine True byComputing == 1
