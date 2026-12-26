-- A goal `p ∨ q` whose sides are each made of several comparisons:
-- `arithmetic` takes them by cases, comparison by comparison (SW-8588).

theorem whichLetter ∀ (six: Nat)
    (h: six < 64):
    six < 26 ∨ (26 ≤ six ∧ six < 52) ∨ (52 ≤ six ∧ six < 62) ∨ six = 62 ∨ six = 63 :=
  arithmetic

-- Both sides of several, neither implied by the facts.
theorem inOneHalf ∀ (n: Nat) (h: n < 20): (0 ≤ n ∧ n < 10) ∨ (10 ≤ n ∧ n < 20) := arithmetic

-- `Int`s, whose equations no one `Bool` was read for.
theorem besideZero ∀ (x: Int) (low: -1 ≤ x) (high: x ≤ 1): x = -1 ∨ x = 0 ∨ x = 1 := arithmetic

-- Sides that are negations and disjunctions.
theorem apartOrNear ∀ (a b: Nat): ¬(a ≤ b ∧ b ≤ a + 1) ∨ (a = b ∨ b = a + 1) := arithmetic

theorem firstOfNested ∀ (a b: Nat): ((a < b ∧ 0 < b) ∨ (b < a ∧ 0 < a)) ∨ (a = b ∧ b = a) := arithmetic

-- A side the facts settle by themselves is proved as before.
theorem alreadySo ∀ (n: Nat) (h: n < 5): (n < 6 ∧ n < 7) ∨ (n = 9 ∧ n < 3) := arithmetic
