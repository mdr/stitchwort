-- expect-warning: W-ARRAY-COPY
-- Changes of the state in a row, with something read before them used in the
-- last: the first copies the array, and what it leaves in the state is new, so
-- the others change that in place and are not warned of (SW-9240).
import Std (Array, IO, List, Nat, State)

type Game = { cells: Array Nat, turn: Nat }

def threeMoves (): {State Game} () :=
  let old := State.get()
  State.modify (game => { game | cells = game.cells.set 0 1 })
  State.modify (game => { game | cells = game.cells.set 1 2 })
  State.modify (game => { game | cells = game.cells.set 2 old.turn })

-- The first change leaves the array as it was: the second is the one that copies.
def turnFirst (): {State Game} () :=
  let old := State.get()
  State.modify (game => { game | turn = game.turn + 1 })
  State.modify (game => { game | cells = game.cells.set 1 old.turn })

-- The old state is put back, so both copy.
def putBack (): {State Game} () :=
  let old := State.get()
  State.modify (game => { game | cells = game.cells.set 1 1 })
  State.put old
  State.modify (game => { game | cells = game.cells.set 1 old.turn })

-- The first change may not have run.
def sometimes (): {State Game} () :=
  let old := State.get()
  if old.turn == 1 then State.modify (game => { game | cells = game.cells.set 1 1 })
  State.modify (game => { game | cells = game.cells.set 1 old.turn })

def main (): {IO} () :=
  let game := State.exec { cells = Array.replicate 3 7, turn = 5 } (() =>
    threeMoves()
    turnFirst()
    putBack()
    sometimes())
  IO.print "${game.cells.toList}"
