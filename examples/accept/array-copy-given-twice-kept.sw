-- expect-warning: W-ARRAY-COPY
-- A value given twice is copied where the function still reads one when it
-- changes the other, or where the caller uses it again, which is told of at the
-- caller's call (docs/codes/W-ARRAY-COPY.md, SW-9258).
import Std (Array, Nat)

def setFirst (old now: Array Nat): Array Nat := now.set 0 (old.getOr 1 0)

def setThenRead (old now: Array Nat): Nat := (now.set 0 1).getOr 0 0 + old.getOr 0 0

def readsAfter (cells: Array Nat): Nat := setThenRead cells cells

def setSame (cells: Array Nat): Array Nat := setFirst cells cells

def keeps (cells: Array Nat): Nat := (setSame cells).size + cells.size
