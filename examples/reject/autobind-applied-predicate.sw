-- expect-error: E-UNKNOWN-NAME
-- A value that a predicate is applied to is never bound automatically, so the
-- misspelt `y` is told, and not taken for any value (SW-5390).
theorem each ∀ (p: a → Prop) (xs: List a) (h: ∀ (x: a) => p x): p y := h y
