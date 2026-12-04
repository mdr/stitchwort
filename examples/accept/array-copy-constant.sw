-- expect-warning: W-ARRAY-COPY
-- A top-level constant is computed once and shared by every use, so a
-- change of it always copies (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

def blank: Array Nat := Array.replicate (count := 3) 0

def setConstant (i: Nat): Nat := (blank.set i 1).size
