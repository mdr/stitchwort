-- expect-warning: W-ARRAY-COPY
-- The array that a `State` starts from is used again: the first change in the
-- run copies it. Told at the start, and at the call that gives one to a
-- function that starts a `State` from it (SW-9059).
import Std (Array, IO, List, Nat, State)

def markAll (cells: Array Nat): Array Nat :=
  State.exec cells (() => (List.range 0 3).forEach (i => State.modify (now => now.set i 1)))

def changedCells (cells: Array Nat): Nat :=
  let after := State.exec cells (() => State.modify (now => now.set 0 1))
  after.getOr 0 0 - cells.getOr 0 0

def bothKept (cells: Array Nat): Nat := (markAll cells).size + cells.getOr 0 0

def blank: Array Nat := Array.replicate 4 0

-- The whole body is the call that copies: its place is the body, not the name.
def marked: Array Nat := markAll blank

def main (): {IO} () := IO.print "${changedCells blank} ${bothKept blank} ${marked.toList}"
