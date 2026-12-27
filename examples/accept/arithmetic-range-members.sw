-- `arithmetic` reads `x ∈ a ..< b` and `x ∉ a ..< b` as the bounds, and proves
-- both from them, whatever the ends are: numbers, however far apart (the list
-- is never written out), variables, or a name for the whole range (SW-8408).
import Std (Int, List, Nat)

theorem dayOf ∀ (x: Int) (lo: 1 ≤ x) (hi: x ≤ 366): x ∈ 1 ..= 366 := arithmetic
theorem below ∀ (n: Nat) (h: n < 100000): n ∈ 0 ..< 100000 := arithmetic
theorem around ∀ (x: Int) (lo: -500 ≤ x) (hi: x < 500): x + 1 ∈ -499 ..= 500 := arithmetic
theorem written: (31: Int) ∈ 1 ..= 100000 := arithmetic

-- From what isn't in one.
theorem after ∀ (x a b: Int) (h: x ∉ a ..< b) (from: a ≤ x): b ≤ x := arithmetic
theorem before ∀ (x a b: Nat) (h: x ∉ a ..= b) (to: x ≤ b): x < a := arithmetic
theorem apart ∀ (x a b: Int) (h: x ∉ a ..< b) (from: a ≤ x) (to: x < b): 1 = 2 := arithmetic
theorem late ∀ (x: Int) (h: x ∉ 1 ..= 366) (from: 0 < x): 366 < x := arithmetic

-- A range with a name.
def minutes: List Nat := 0 ..< 1440

theorem inDay ∀ (n: Nat) (h: n < 1440): n ∈ minutes := arithmetic
theorem ofDay ∀ (n: Nat) (h: n ∈ minutes): n / 60 < 24 := arithmetic
theorem pastDay ∀ (n: Nat) (h: n ∉ minutes): 1440 ≤ n := arithmetic
