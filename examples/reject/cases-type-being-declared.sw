-- expect-error: E-CASES
-- A type has no constructors while its own are being checked, but it isn't
-- empty: `x: Bad` in scope proves nothing (SW-7740).
type Bad = | MkBad (x: Bad) (h: (cases: 1 = 2) = (cases: 1 = 2))
