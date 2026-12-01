-- expect-error: E-PARSE
-- A bounded binder is explicit (D3841): `[x ∈ xs]` after `∀` is not a
-- parameter, as `[x]` isn't.
def AllZero (xs: List Nat): Prop := ∀ [x ∈ xs] => x = 0
