import Std (List, Nat, Int, Bool, Text, auto, Option)

theorem a1 ∀ (a b c: Nat) (h: ¬(a = 1 ∨ b = 2 ∨ c = 3)): c ≠ 3 := auto
theorem a2 ∀ (a b c: Nat) (h: ¬((a = 1 ∨ b = 2) ∨ c = 3)): b ≠ 2 := auto
theorem a3 ∀ (a b c d: Nat) (h: ¬((a = 1 ∨ b = 2) ∨ (c = 3 ∨ d = 4))): d ≠ 4 := auto
theorem a4 ∀ (a b c: Nat) (h: ¬(a = 1 ∨ b = 2) ∧ ¬(c = 3 ∨ a = 7)): c ≠ 3 := auto
theorem a5 ∀ (a b c: Nat) (h: ¬(a ≥ 5 ∨ b ≥ a)): b < 5 := arithmetic
theorem a6 ∀ (a b c: Nat) (h: ¬(a ≥ 5 ∨ (b ≥ a ∨ c ≥ b))): c + 2 < 5 := arithmetic
theorem a7 ∀ (a b: Nat) (h: ¬(a ≥ 5 ∨ b ≥ a)): b < 5 := auto
-- a proof that is itself a lambda
theorem a8 ∀ (a b: Nat) (p: a < 2) (q: b < 2): a + b < 4 :=
  let h: ¬(a ≥ 2 ∨ b ≥ 2) := (e => match e with
    | Inl l => arithmetic
    | Inr r => arithmetic)
  arithmetic
-- under several binders
theorem a10 ∀ (n: Nat): ∀ (i j: Nat) (h: ¬(i ≥ n ∨ j ≥ i)) (k: Nat) (g: ¬(k ≥ j ∨ n = 0)) => k < n := auto
def under (xs: List Nat) (n: Nat): List Nat :=
  xs.map (i => xs.foldLeft 0 (acc j => if h: i >= xs.length || j >= 3 || acc >= 100 then acc else acc + xs.getLt i))
-- inside match arms and lets
def deep (xs: List Nat) (o: Option Nat) (i: Nat): Nat := match o with
  | Some j =>
    let k := j + 1
    if h: i >= xs.length || k >= xs.length || k == 0 then 0 else xs.getLt i + xs.getLt k
  | None => 0
-- ints
theorem a11 ∀ (a b: Int) (h: ¬(a ≥ 5 ∨ b ≥ a)): b < 5 := arithmetic
-- implication-shaped ¬ that is not Or
-- Or of Bool tests
theorem a13 ∀ (p q: Bool) (h: ¬(p ∨ q)): p = False := auto
theorem a9 ∀ (n: Nat): ∀ (i j: Nat) (h: ¬(i ≥ n ∨ j ≥ i)) (k: Nat) (g: ¬(k ≥ j ∨ n = 0)) => k < n := (i j h k g => arithmetic)
theorem a14 ∀ (n: Nat): ∀ (i j: Nat) (h: ¬(i ≥ n ∨ j ≥ i)) (k: Nat) (g: ¬(k ≥ j ∨ n = 0)) => k < n := (i j h k g => auto)
theorem a15 ∀ (a b: Nat) (h: ¬(a ≥ 2 ∨ b ≥ 2) ∧ ¬(a = 0 ∨ b = 0)): a + b = 2 := arithmetic
