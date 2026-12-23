-- Refused: the `else` branch of `a || b` holds `¬(a ∨ b)`, which `auto`
-- doesn't take apart, named or not.
def elseKnows (xs: List Nat) (i x: Nat): Nat := if i >= xs.length || xs.getLt i == x then 0 else xs.getLt i

def elseKnowsNamed (xs: List Nat) (i x: Nat): Nat := if h: i >= xs.length || x == 3 then 0 else xs.getLt i
