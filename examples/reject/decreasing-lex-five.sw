-- expect-error: E-DECREASING
-- A lexicographic measure has at most four parts.
import Std (Nat)

def countDown (a b c d e: Nat): Nat
    decreasing (a, b, c, d, e)
:=
  match e with
    | Zero => 0
    | Succ k => countDown a b c d k [decreasing := arithmetic]
