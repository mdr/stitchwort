-- expect-error: E-TYPE-MISMATCH
-- The mismatch is `List` against `Option`; the unknown inside the `List`
-- has no note, so it is printed as a bare `_`, not `_a`.

def d: List (Option Nat) := [[]]
