-- `State.modify f` applies `f` to the state its handler holds, which is
-- unshared when nothing else took it: no W-ARRAY-COPY, also in a definition
-- that leaves the state to its caller. What was read from the state before
-- the change, and isn't used after it, holds nothing.
import Std (Array, List, Nat, State)

def mark (i: Nat): {State (Array Nat)} () := State.modify (cells => cells.set i 1)

def markAll (cells: Array Nat) (n: Nat): Array Nat :=
  State.exec cells (() => (List.range 0 n).forEach (i => State.modify (cells => cells.set i 1)))

def markNext (i: Nat): {State (Array Nat)} () :=
  let cells := State.get()
  let next := cells.getOr i 0 + 1
  State.modify (cells => cells.set i next)
