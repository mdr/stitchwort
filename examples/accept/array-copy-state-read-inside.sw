-- expect-warning: W-ARRAY-COPY
-- What `State.get` gave is read only inside the function that changes the
-- state: the function keeps the value while it runs, so the change copies.
-- `bump` in `array-copy-state-read-first.sw` reads first, and doesn't (SW-9058).
import Std (Array, IO, Nat, State)

def bump (i: Nat): {State (Array Nat)} () :=
  let old := State.get()
  State.modify (cells => cells.set i (old.getOr i 0 + 1))

type Game = { cells: Array Nat, turn: Nat }

-- A record that holds the array is kept the same way, though only its other
-- field is read.
def writeTurn (i: Nat): {State Game} () :=
  let game := State.get()
  State.modify (now => { now | cells = now.cells.set i game.turn })

def main (): {IO} () :=
  let cells := State.exec (Array.replicate 3 7) (() => (bump 1; bump 2))
  let game := State.exec { cells = cells, turn = 5 } (() => writeTurn 0)
  IO.print "${game.cells.toList}"
