-- What `State.get` gave is read before the change and not after it: nothing
-- holds the array when it changes, and there is no W-ARRAY-COPY. Beside
-- `array-copy-state-read-inside.sw` (SW-9058).
import Std (Array, IO, Nat, State)

def bump (i: Nat): {State (Array Nat)} () :=
  let old := State.get()
  let next := old.getOr i 0 + 1
  State.modify (cells => cells.set i next)

type Game = { cells: Array Nat, turn: Nat }

-- Read through a field of a record.
def bumpCell (i: Nat): {State Game} () :=
  let game := State.get()
  let next := game.cells.getOr i 0 + game.cells.size + game.turn
  State.modify (now => { now | cells = now.cells.set i next })

def main (): {IO} () :=
  let cells := State.exec (Array.replicate 3 7) (() => (bump 1; bump 2))
  let game := State.exec { cells = cells, turn = 5 } (() => bumpCell 0)
  IO.print "${game.cells.toList}"
