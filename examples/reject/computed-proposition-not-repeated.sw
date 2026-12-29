-- expect-error: E-TYPE-MISMATCH
-- A comparison of numbers computes to `True = True` or `False = True`, which
-- says nothing about it: only the comparison is shown.
import Std (Nat)

type Crate = { size: Nat, small: size < 10 }

def light (n: Nat): Crate := { size = 8, small = n }

def heavy (n: Nat): Crate := { size = 12, small = n }
