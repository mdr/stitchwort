-- expect-warning: W-ARRAY-COPY
-- A change of the state in the arm of a `match`, or in a function that is
-- called, with something read before it still held: each copies the array and is
-- warned of, in an arm at the change, else at the call (SW-9246).
import Std (Array, IO, List, Nat, Option, State)

type Game = { cells: Array Nat, turn: Nat }

def Game.mark (game: Game) (i: Nat): Game := { game | cells = game.cells.set i 1 }

-- The function given to `State.modify` holds `old` while it runs.
def inAnArm (at: Option Nat): {State Game} () :=
  let old := State.get()
  match at with
    | Some i => State.modify (game => { game | cells = game.cells.set i old.turn })
    | None => ()

-- What comes after the `match` holds it too, here in an arm of an arm.
def usedAfter (at: Option Nat): {State Game} Nat :=
  let old := State.get()
  let found := match at with
    | Some i =>
      match i with
        | Zero =>
          State.modify (game => { game | cells = game.cells.set i 4 })
          1
        | Succ before =>
          State.modify (game => { game | cells = game.cells.set before 5 })
          2
    | None => 0
  found + old.turn

-- Read out first: in place.
def readFirst (at: Option Nat): {State Game} () :=
  let old := State.get()
  match at with
    | Some i =>
      let turn := old.turn
      State.modify (game => { game | cells = game.cells.set i turn })
    | None => ()

def next (i: Nat): {State Game} () := State.modify (game => { game | cells = game.cells.set i 9 })

-- The call of `next` copies, and what that leaves is new: the call after it, and
-- the function named, change it in place.
def byCalls (): {State Game} Nat :=
  let old := State.get()
  next 0
  next 1
  State.modify (game => game.mark 2)
  old.turn

-- Not so if the arrays have changed places in between.
type Two = { front: Array Nat, back: Array Nat }

def Two.swap (two: Two): Two := { front = two.back, back = two.front }

def swapped (): {State Two} Nat :=
  let old := State.get()
  State.modify (two => { two | back = two.back.set 0 1 })
  State.modify Two.swap
  State.modify (two => { two | back = two.back.set 0 2 })
  old.front.size

def main (): {IO} () :=
  let start: Game := { cells = Array.replicate 3 7, turn = 5 }
  let (game, n) := State.run start (() =>
    inAnArm (Some 1)
    let n := usedAfter (Some 2)
    readFirst (Some 0)
    n + byCalls ())
  let (two, m) := State.run { front = Array.replicate 2 0, back = Array.replicate 2 0 } swapped
  IO.print "${game.cells.toList} ${n} ${two.front.toList} ${two.back.toList} ${m}"
