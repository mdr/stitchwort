-- expect-warning: W-ARRAY-COPY
-- A state that is read and never used is held all the same: nothing lets go of
-- it, so the next change copies the array (SW-9239).
import Std (Array, IO, Nat, State)

def mark (i: Nat): {State (Array Nat)} () :=
  let before := State.get()
  State.modify (cells => cells.set i 1)

def main (): {IO} () := IO.print "${(State.exec (Array.replicate 3 7) (() => mark 1)).toList}"
