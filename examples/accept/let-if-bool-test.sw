-- A `let` whose value is an `if` (which computes to a helper named like a
-- lifted `match`'s, but isn't one the user wrote), used as a `Bool` test:
-- accepted, decided at each argument. Nothing reads the `let` as headed by
-- a `match` (`let_value_heads_match`, SW-6969).
import Std (List, Nat)

def probe (xs: List (Nat, Nat)): List (Nat, Nat) :=
  let f := (p: (Nat, Nat)) => if p.fst = 0 then 1 = 2 else p.fst > p.snd
  xs.filter f
