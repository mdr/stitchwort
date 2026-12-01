-- expect-error: E-PARSE
-- A bounded binder is followed by `=>`, as every quantifier's parameters
-- are (D3841); `->` is the arrow inside the body.
def AllZero (xs: List Nat): Prop := ∀ (x ∈ xs) -> x = 0
