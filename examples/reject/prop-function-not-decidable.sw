-- expect-error: E-TYPE-MISMATCH
-- A function returning a proposition is decided at each argument where a
-- `Bool` function is expected only if the proposition has a decision
-- procedure: an `exists` over `Nat` has none.

def Even (n: Nat): Prop := exists (k: Nat) => n = 2 * k

def evens (xs: List Nat): List Nat := xs.filter Even
