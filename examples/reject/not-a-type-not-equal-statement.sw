-- expect-error: E-NOT-A-TYPE
-- In a statement `a != b` is the proposition `Not (a = b)`, unless the other
-- side is a `Bool`. That isn't tried for a `!=` with a comparison for a side of
-- its own, so the `=` compares propositions and `d` isn't one. Reported at the
-- `!=`, with how to write the `Bool`.
theorem notEqualIsNot (a b: Nat) (c d: Bool): ((a < b) != c) = d := byComputing
