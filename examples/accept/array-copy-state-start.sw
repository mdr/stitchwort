-- The array that a `State` starts from isn't used again, or isn't changed, or
-- is no array: no W-ARRAY-COPY. Beside `array-copy-state-start-kept.sw`
-- (SW-9059).
import Std (Array, IO, List, Nat, State)

def markAll (cells: Array Nat): Array Nat :=
  let size := cells.size
  State.exec cells (() => (List.range 0 size).forEach (i => State.modify (now => now.set i 1)))

-- Only read by the run, and used again.
def readTwice (cells: Array Nat): Nat :=
  let first := State.eval cells (() => State.get().getOr 0 0)
  first + cells.size

-- The state is a number, beside an array that is used again.
def countUp (cells: Array Nat): Nat := State.exec 0 (() => State.modify (n => n + cells.size)) + cells.size

def main (): {IO} () :=
  let cells := markAll (Array.replicate 3 0)
  IO.print "${readTwice cells} ${countUp cells}"
