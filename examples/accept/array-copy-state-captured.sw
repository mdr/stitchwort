-- expect-warning: W-ARRAY-COPY
-- A function that has captured what `State.get` gave holds all of it, though it
-- only reads a number of it, for as long as something holds the function. A
-- change of the state while it does copies the array (SW-9239).
import Std (Array, IO, Nat, State)

type Game = { cells: Array Nat, turn: Nat }

type Tools = { plus: Nat → Nat, name: Nat }

def applyTo (change: Nat → Nat) (n: Nat): Nat := change n

def byFunction (): {State Game} () :=
  let old := State.get()
  let plus := (i: Nat) => i + old.turn
  State.modify (game => { game | cells = game.cells.set 1 (plus 2) })

def byFunctionOfFunction (): {State Game} () :=
  let old := State.get()
  let plus := (i: Nat) => i + old.turn
  let twice := (i: Nat) => plus (plus i)
  State.modify (game => { game | cells = game.cells.set 1 (applyTo twice 2) })

def byRecord (): {State Game} () :=
  let old := State.get()
  let tools: Tools := { plus = i => i + old.turn, name = 1 }
  State.modify (game => { game | cells = game.cells.set 1 (tools.plus 2) })

def usedAfter (): {State Game} Nat :=
  let old := State.get()
  let plus := (i: Nat) => i + old.turn
  State.modify (game => { game | cells = game.cells.set 1 5 })
  plus 2

def main (): {IO} () :=
  let run := (change: () → {State Game} ()) =>
    (State.exec { cells = Array.replicate 3 7, turn = 5 } (() => change())).cells.toList
  IO.print "${run byFunction} ${run byFunctionOfFunction} ${run byRecord}"
