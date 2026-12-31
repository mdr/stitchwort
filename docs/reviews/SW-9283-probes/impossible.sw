-- The advice in `advice` is followed in `named`, which is refused; it means `cases` without a name.
theorem advice ∀ (x: Nat) (h: None = Some x): 1 = 2 := h.impossible

theorem named ∀ (x: Nat) (h: None = Some x): 1 = 2 := cases h

theorem bare ∀ (x: Nat) (h: None = Some x): 1 = 2 := cases
