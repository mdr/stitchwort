-- expect-error: E-CANNOT-INFER
-- Two record types share the field name `letters` with different field
-- types, and nothing says which one the literal is: the error names both and
-- shows the annotation that picks one.

type BoxId = { letters: Text }

type Template = { letters: List (Option Char) }

def BoxId.size (boxId: BoxId): Nat := boxId.letters.length

test "an unannotated literal" := { letters = "abcdef" }.size == 6
