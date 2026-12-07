-- expect-error: E-DECREASING
-- The unnamed equation of a `match` on a recursive call, `down k = Succ j`,
-- read by `arithmetic` for a proof other than a call's: the message says the
-- equation can't be used, without naming it.
import Std (Nat)

def predOf (m: Nat) (positive: 0 < m): Nat := m - 1

def down (n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ k =>
      match down k with
        | Zero => 1
        | Succ j => predOf (down k) arithmetic
