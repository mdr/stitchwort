-- `||` with names today: nest, and the two `then` results are written twice.
def nestedOr (xs: List Nat) (i x: Nat): Nat :=
  if outside: i >= xs.length then 1
  else if same: xs.getLt i = x then 1
  else 0

-- An implication's right side already knows its left.
theorem imp ∀ (xs: List Nat) (i x: Nat) (h: i < xs.length → xs.getLt i = x) (r: i < xs.length): xs.getLt i = x := h r

-- A statement today: two hypotheses, the second after the first.
theorem two ∀ (xs: List Nat) (i x: Nat) (inRange: i < xs.length) (same: xs.getLt i = x): xs.getLt i = x := same
