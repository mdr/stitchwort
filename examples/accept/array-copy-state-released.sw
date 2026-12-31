-- What `State.get` gave, or a function that has captured it, is let go of
-- before the change: the array is changed in place, and there is no
-- W-ARRAY-COPY. Beside `array-copy-state-captured.sw` (SW-9239).
import Std (Array, IO, List, Nat, State)

type Game = { cells: Array Nat, turn: Nat }

-- The function has given its number before the change.
def calledFirst (): {State Game} () :=
  let old := State.get()
  let plus := (i: Nat) => i + old.turn
  let next := plus 2
  State.modify (game => { game | cells = game.cells.set 1 next })

def foldedFirst (): {State Game} () :=
  let old := State.get()
  let total := [0, 1, 2].foldLeft 0 (sum i => sum + old.cells.getOr i 0)
  State.modify (game => { game | cells = game.cells.set 1 total })

-- A function of a number that was read from it has captured only the number.
def numberCaptured (): {State Game} () :=
  let old := State.get()
  let turn := old.turn
  let plus := (i: Nat) => i + turn
  State.modify (game => { game | cells = game.cells.set 1 (plus 2) })

def anotherName (): {State Game} () :=
  let old := State.get()
  let same := old
  let next := same.turn
  State.modify (game => { game | cells = game.cells.set 1 next })

def main (): {IO} () :=
  let game := State.exec { cells = Array.replicate 3 7, turn = 5 } (() =>
    calledFirst()
    foldedFirst()
    numberCaptured()
    anotherName())
  IO.print "${game.cells.toList}"
