-- `auto` finds a bound that is one side of a conjunction in scope.
def useAnd (xs: List Nat) (i x: Nat) (h: i < xs.length ∧ x = 3): Nat := xs.getLt i

def thenBranch (xs: List Nat) (i x: Nat): Nat := if h: i < xs.length && x == 3 then xs.getLt i else 0
