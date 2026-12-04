-- expect-warning: W-ARRAY-COPY
-- A change whose array is used again afterwards copies it first, so the
-- old version can still be read (docs/codes/W-ARRAY-COPY.md). The second
-- label points at the later use. A call of the program's own function that
-- changes its parameter warns at the call that passes the shared array.
import Std (Array, Nat)

def setThenRead (array: Array Nat) (i: Nat): Nat := (array.set i 7).getOr i 0 + array.getOr i 0

def bumpAt (array: Array Nat) (i: Nat): Array Nat := array.set i (array.getOr i 0 + 1)

def bumpShared (array: Array Nat): Nat := (bumpAt array 0).size + array.size
