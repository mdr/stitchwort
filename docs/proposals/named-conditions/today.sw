-- 1. Unnamed: checks. The right side knows the left.
def isAt (xs: List Nat) (i x: Nat): Bool := i < xs.length && xs.getLt i == x

-- 2. Nested, with names: checks, and both facts are at hand.
def nested (xs: List Nat) (i x: Nat): Nat := if inRange: i < xs.length then if same: xs.getLt i = x then 1 else 0 else 0
