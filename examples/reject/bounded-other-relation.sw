-- expect-error: E-PARSE
-- Only `∈` bounds a variable after a quantifier (D3841): `(n < 10)` isn't a
-- binder, and the note shows the condition written out.
def SomeSmall: Prop := ∃ (n < 10) => n * n = 49
