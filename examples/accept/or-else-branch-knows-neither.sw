-- The `else` branch of `if h: a || b` knows that neither holds: `auto` reads
-- `¬(a ∨ b)` as `¬a` and `¬b`, as it reads `a ∧ b` as its sides (SW-7701).
namespace OrElseBranch

import Std (List, Nat, auto)

def why (xs: List Nat) (i x: Nat) (outside: i ≥ xs.length ∨ x < 3): Nat := 0

def named (xs: List Nat) (i x: Nat): Nat := if h: i >= xs.length || x < 3 then why xs i x h else xs.getLt i

-- Without a name, the right side knows that the left is false, and uses
-- it; the `else` branch still knows that neither holds (SW-7755).
def unnamed (xs: List Nat) (i x: Nat): Nat := if i >= xs.length || xs.getLt i == x then 0 else xs.getLt i

def differing (xs: List Nat) (i x: Nat) (inside: i < xs.length) (differs: xs.getLt i ≠ x): Nat := 0

def unnamedRight (xs: List Nat) (i x: Nat): Nat :=
  if i >= xs.length || xs.getLt i == x then 0 else differing xs i x auto auto

theorem notLeft ∀ (a b: Nat) (h: ¬(a = 1 ∨ b = 2)): a ≠ 1 := auto

theorem notRight ∀ (a b: Nat) (h: ¬(a = 1 ∨ b = 2)): b ≠ 2 := auto

theorem below ∀ (i n: Nat) (q: Prop) (h: ¬(i ≥ n ∨ q)): i < n := auto

theorem belowOfThree ∀ (i n x: Nat) (h: ¬(x = 3 ∨ x = 5 ∨ i ≥ n)): i < n := auto
