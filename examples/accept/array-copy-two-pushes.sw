-- expect-warning: W-ARRAY-COPY
-- Two changes of one array in one expression: the first copies, since the
-- array is used again, and the second is its last use and changes it in
-- place, so only the first warns (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

def pushTwice (array: Array Nat): (Array Nat, Array Nat) := (array.push 1, array.push 2)
