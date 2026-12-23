def negated (xs: List Nat) (i x: Nat): Bool := !(i < xs.length) || xs.getLt i == x
