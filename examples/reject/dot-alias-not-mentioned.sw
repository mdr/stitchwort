-- expect-error: E-UNKNOWN-FIELD
-- `digits` is a hand-written `List Int`, whose type doesn't mention `Code`,
-- so `.numericPart` is looked up in `List`, and then among the aliases this
-- file sees: `Code` is a `List Nat`, which `digits` isn't, so nothing fits.

type Code = List Nat

def Code.numericPart (code: Code): Nat := code.foldLeft 0 (number digit => 10 * number + digit)

def handWritten (digits: List Int): Nat := digits.numericPart
