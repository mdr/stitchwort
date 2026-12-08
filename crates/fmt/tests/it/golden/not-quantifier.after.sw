-- A quantifier after `¬` takes the rest of the expression, so `¬∀` and `¬∃`
-- need no brackets; brackets that end the quantifier sooner stay.
theorem a: ¬∀ (n: Nat) => n = 0 := sorry

theorem b: ¬∃ (n: Nat) => n + 1 = 0 := sorry

theorem c: 1 = 1 ∧ ¬∀ (n: Nat) => n = 0 := sorry

theorem d: (¬∀ (n: Nat) => n = 0) ∧ 1 = 1 := sorry

theorem e: ¬¬∀ (n: Nat) => n = n := sorry

theorem f: ¬(∀ (n: Nat) => n = 0) := sorry

theorem g: ¬∀ (someVeryLongName anotherVeryLongName: Nat) => someVeryLongName + anotherVeryLongName
      = anotherVeryLongName + someVeryLongName
      ∧ someVeryLongName = 0 :=
  sorry
