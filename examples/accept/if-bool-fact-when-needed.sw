-- An `if` on a `Bool` test in a definition (an `∨`, an `==`, a `Bool`
-- function) gives its branches the test's fact when an `arithmetic` or an
-- `auto` in them fails without it. `byFacts` and `cases` don't ask for it, so
-- there the test is named (SW-8367).
import Std (Nat)

def small (n: Nat): Bool := n < 5

def needApart (a b: Nat) [auto apart: a ≠ b]: Nat := a

def either (a b: Nat): Nat :=
  if a < b ∨ b < a then
    let apart: a ≠ b := arithmetic
    1
  else
    let same: a = b := arithmetic
    2

def byFunction (n: Nat): Nat :=
  if small n then
    let below: n < 9 := arithmetic
    1
  else 2

def byAuto (a b: Nat): Nat := if a == b then 0 else needApart a b

def named (a b: Nat): Nat :=
  if h: a < b ∨ b < a then
    let apart: a ≠ b := cases
    1
  else 2
