-- expect-error: E-AUTO-STUCK
-- Only `need b` is wrong. The first test's fact proves the read of `a`, so
-- the error is at `need b`, not at the read.
import Std (List, Nat)

def need (n: Nat) [auto ok: n <= 5]: Nat := n

def laterMissing (xs: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length || x == 3 then 0
  else if xs.getLt a == x then 1
  else need b
