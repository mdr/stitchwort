-- expect-error: E-TYPE-MISMATCH
-- A `_` isn't a function's argument: `_ + 1` is no function (SW-9153).
import Std (List, Nat)

def next (ns: List Nat): List Nat := ns.map (_ + 1)
