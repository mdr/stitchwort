-- expect-error: E-TYPE-MISMATCH
-- Spreading a value of a type variable, with no `ToList` dictionary in scope:
-- the note says to take one as an `[auto d: ToList c item]` parameter.
def items (xs: c): List Nat := [..xs]
