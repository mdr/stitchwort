-- expect-error: E-ARITHMETIC
-- The test's fact is all the `if` gives: `s == "a"` says nothing of `n`
-- (SW-7942).

type Pos = { n: Nat, ok: 0 < n }

def positive (n: Nat) (s: Text): Option Pos := if s == "a" then None else Some { n, ok = arithmetic }
