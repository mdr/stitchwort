-- expect-error: E-CALC-RELATION
-- `↔` steps are between propositions and `<` steps between numbers, so one
-- chain can't have both.
theorem bad ∀ (a b: Nat) (p: Prop) (h1: p ↔ a < b) (h2: b < 3): p := calc p
  _ ↔ (a < b) := h1
  _ < 3 := h2
