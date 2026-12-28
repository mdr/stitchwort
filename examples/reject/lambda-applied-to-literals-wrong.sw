-- expect-error: E-TYPE-MISMATCH
-- The second argument is a number, so `b.length` is the mistake, not that
-- `b`'s type isn't known. (SW-3901)
import Std (Bool, List, Nat)

def both: Nat := ((a) (b) => a.length + b) [1] [True]
