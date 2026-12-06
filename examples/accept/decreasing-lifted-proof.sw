-- A proof written inside a computing definition (a recursive call's
-- `[decreasing := …]`, a tactic passed as an argument) becomes a hidden
-- theorem of its own, `digits.%step.%proof1`, and the definition calls it:
-- the definition mentions the proof by its statement only, so rewriting the
-- proof leaves the definition's hash alone, and what the proof used isn't
-- needed to read the definition (docs/proposals/importer-needs.md §3.2).
-- Nothing that checks the definition can tell: a proof never computes while
-- checking, so `byComputing` still runs the definition through it.

import Std (List, Nat)

def digits (n: Nat) (acc: List Nat): List Nat
    decreasing n
:=
  if big: Nat.leq n 9 = False then digits (n / 10) [n % 10, ..acc] [decreasing := arithmetic] else [n, ..acc]

theorem digitsOf1234: digits 1234 [] = [1, 2, 3, 4] := byComputing

-- A tactic passed for a proof parameter, in a computing body.
def less (a b: Nat) (fits: b <= a): Nat := a - b

def twoMore (n: Nat): Nat := less (n + 2) n arithmetic

theorem twoMoreOf5: twoMore 5 = 2 := byComputing

test "digits" := digits 907 [] == [9, 0, 7]
