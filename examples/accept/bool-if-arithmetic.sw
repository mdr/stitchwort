-- A plain `if` on a `Bool` test gives its branches the test's fact where an
-- `arithmetic` in one needs it, as it does for `auto`: `n == 0` is `n ≠ 0`
-- in the `else` branch (SW-7942).

type Pos = { n: Nat, ok: 0 < n }

def positive (n: Nat): Option Pos := if n == 0 then None else Some { n, ok = arithmetic }

def halved (n: Nat): Option Pos :=
  if n == 0 then None
  else
    let half := (n + 1) / 2
    let ok: 0 < half := arithmetic
    Some { n = half, ok }

test "zero has none" := (positive 0).isNone
test "five is positive" := (positive 5).map (.n) == Some 5
test "half of five" := (halved 5).map (.n) == Some 3
