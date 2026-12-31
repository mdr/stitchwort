-- A state that is read and never used isn't held, so the next change is in
-- place: no W-ARRAY-COPY (SW-9258).
import Std (Array, IO, Nat, State)

def mark (i: Nat): {State (Array Nat)} () :=
  let before := State.get()
  State.modify (cells => cells.set i 1)

def main (): {IO} () := IO.print "${(State.exec (Array.replicate 3 7) (() => mark 1)).toList}"
