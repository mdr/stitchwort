-- expect-error: E-UNKNOWN-NAME
-- Of a kind that takes a type and a value, only the type argument is bound
-- automatically: `a`, not `n` (SW-5390).
def keep (sized: Type → Nat → Type) (x: sized a n): sized a n := x
