-- expect-error: E-TYPE-MISMATCH
-- A comprehension reads from a list, or a container with a `ToList`
-- instance; a `Text` has none on purpose, and the note says to write `.chars`.
def letters (t: Text): List Char := [for c in t => c]
