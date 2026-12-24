-- expect-error: E-UNKNOWN-FIELD
-- `tail` is a field of `Cons` only, so a list has no `.tail`; the note says
-- how the rest of a list is written.
def rest (points: List Nat): List Nat := points.tail
