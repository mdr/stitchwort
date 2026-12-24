-- expect-error: E-ARITHMETIC
-- The test's fact doesn't help the wrong branch, and the error lists it
-- among the facts `arithmetic` had (SW-7942).

type Pos = { n: Nat, ok: 0 < n }

def positive (n: Nat): Option Pos := if n == 0 then Some { n, ok = arithmetic } else None
