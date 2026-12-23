def namedOr (xs: List Nat) (i x: Nat): Nat := if h: i >= xs.length || xs.getLt i == x then 1 else 0
