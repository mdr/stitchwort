-- expect-error: E-AUTO-FALSE
-- A proof field left out whose statement is decided false names the field.

type Space = { width: Nat, height: Nat, widthPositive: width ≠ 0 }

def empty: Space := { width = 0, height = 3 }
