-- The `else` branch of `if h: a || b` knows that neither holds: `auto` reads
-- `¬(a ∨ b)` as `¬a` and `¬b`, as it reads `a ∧ b` as its sides (SW-7701).
namespace OrElseBranch

import Std (List, Nat, auto)

def why (xs: List Nat) (i x: Nat) (outside: i ≥ xs.length ∨ x < 3): Nat := 0

def named (xs: List Nat) (i x: Nat): Nat := if h: i >= xs.length || x < 3 then why xs i x h else xs.getLt i

theorem notLeft ∀ (a b: Nat) (h: ¬(a = 1 ∨ b = 2)): a ≠ 1 := auto

theorem notRight ∀ (a b: Nat) (h: ¬(a = 1 ∨ b = 2)): b ≠ 2 := auto

theorem below ∀ (i n: Nat) (q: Prop) (h: ¬(i ≥ n ∨ q)): i < n := auto

theorem belowOfThree ∀ (i n x: Nat) (h: ¬(x = 3 ∨ x = 5 ∨ i ≥ n)): i < n := auto
