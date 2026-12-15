-- expect-error: E-CASES
-- expect-warning: L-FORALL-ARROW
-- The after-colon form is kept to match the ticket's probe.
-- `cases` splits the hypothesis `a ∨ b` into a case with `a` and one with
-- `b`; neither proves `c`, so the error is about the case left open, not
-- "nothing to split on".
theorem splitIt ∀ (a b c: Prop) (h: a ∨ b): c := cases
