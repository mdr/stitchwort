-- expect-error: E-UNKNOWN-NAME
-- An argument given by name binds nothing: `q` may be a misspelt `a`.
def size [a: Type] (_xs: List a): Nat := 0

theorem misspelt ∀ (xs: List a): size [a := q] xs = 0 := byComputing
