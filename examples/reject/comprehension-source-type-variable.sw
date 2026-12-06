-- expect-error: E-TYPE-MISMATCH
-- A comprehension reading from a value of a type variable, with no `ToList`
-- dictionary in scope: the note says to take one as an `[auto d: ToList c …]`
-- parameter.
def firsts (xs: c): List Nat := [for x in xs => x]
