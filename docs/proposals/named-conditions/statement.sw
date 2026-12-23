theorem inRange ∀ (xs: List Nat) (i x: Nat) (h: i < xs.length ∧ xs.getLt i = x): i < xs.length := h.left
