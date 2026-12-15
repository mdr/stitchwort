-- expect-error: E-CANNOT-INFER
-- An untyped literal that leaves out a proof field isn't matched to the
-- record type by its field names; the note says which type it could be,
-- and to annotate the literal.

type Seed = { letters: List Char, long: 2 ≤ letters.length }

def lettersOf (letters: List Char): List Char :=
  let seed := { letters }
  letters
