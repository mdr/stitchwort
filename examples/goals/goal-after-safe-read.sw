-- The goal is in a branch whose fact, `(xs.getLt a == x) = False`, holds the
-- call of the read's lifted proof, an unknown gone by the time the goal is
-- shown.
import Std (List, Nat)

def need (n: Nat) [auto ok: n <= 5]: Nat := n

def goalAfterRead (xs: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length || x == 3 then 0
  else if xs.getLt a == x then 0
  else if b > 5 || x == 4 then 0
  else need b + xs.getLt x [ok := ?]
