-- expect-error: E-TYPE-MISMATCH
-- The type of the `match` holds an instance wanted under the `if`'s proof,
-- which isn't in scope where the mismatch is reported (SW-8699).
import Std (Map, Nat, Text)

def orLookUp (n: Nat): Text :=
  (if n > 2 then n else (Map.fromList [(1, n)]).getOr 1 n) |>
    ((z: Nat) => match (z, 2) with
      | (a, b) => a)
