-- `arithmetic` reads `¬(p ∧ q)` as `¬p ∨ ¬q` where both sides are comparisons,
-- such as the `else` of `if h: p && q` holds (SW-8752).
import Std (Int, List, Nat)

theorem other ∀ (a b: Nat) (h: ¬(a < 5 ∧ b < 5)) (small: a < 3): 5 ≤ b := arithmetic
theorem either ∀ (a b: Int) (h: ¬(a < 5 ∧ b < 5)): a + b ≥ 5 ∨ a < 0 ∨ b < 0 := arithmetic
theorem three ∀ (a b: Nat) (h: ¬(a < 5 ∧ b < 5 ∧ a = b)) (small: a < 3) (same: a = b): 5 ≤ b := arithmetic
theorem sides ∀ (a b c: Nat) (h: ¬((a < 5 ∨ c = 2) ∧ b < 5)) (two: c = 2): 5 ≤ b := arithmetic
theorem inRange ∀ (a b: Nat) (h: ¬(a ∈ 0 ..< 10 ∧ b < 5)) (small: a < 3): 5 ≤ b := arithmetic
theorem unequal ∀ (a b: Int) (h: ¬(a ≠ b ∧ b ≤ 5)) (small: b < 3): a = b := arithmetic
theorem part ∀ (a b: Nat) (h: ¬(a < 5 ∧ b < 5) ∧ a < 5): ¬(b < 5) := arithmetic

def larger (a b: Nat): Nat :=
  if h: a < 5 && b < 5 then a + b
  else
    let known: 5 ≤ a ∨ 5 ≤ b := arithmetic
    a
