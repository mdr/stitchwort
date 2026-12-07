-- expect-error: E-DECREASING
-- With `decreasing (a, b, c)`, a call may let a part grow only when an
-- earlier one gets smaller. This one keeps the first, makes the second
-- bigger and the third smaller, so the triple doesn't come before the
-- parameters': the message shows both triples and what would do.
import Std (Nat)

def countDown (a b c: Nat): Nat
    decreasing (a, b, c)
:=
  match c with
    | Zero => 0
    | Succ k => countDown a (b + 1) k
