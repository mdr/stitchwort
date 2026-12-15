-- `cases` splits a hypothesis `a ∨ b` when each side then closes the goal
-- (here by the implications), the case `cases-or-hypothesis-open` shows
-- failing when neither does.
theorem splitIt ∀ (a b c: Prop) (h: a ∨ b) (ha: a → c) (hb: b → c): c := cases
