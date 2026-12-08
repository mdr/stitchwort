-- expect-error: E-TYPE-MISMATCH
-- The same for a whole numeral: the `1` in the type is a `Nat` before the
-- body, which decides on `Int`, is checked (SW-6244).
import Std (Decidable, Int)

def same: Decidable (1 = 1) := Int.decEq 1 1
