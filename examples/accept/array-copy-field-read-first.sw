-- Reading an item of an array in a record's field before that field is changed
-- holds nothing: in a `let`, in the change's own arguments or in a condition,
-- the array is let go of once it is read, so the change is in place (SW-9179;
-- docs/codes/W-ARRAY-COPY.md).
import Std (Array, IO, Nat)

type Game = { cells: Array Nat, turn: Nat }

def Game.bump (game: Game): Game :=
  let next := game.cells.getOr 1 0 + 1
  { game | cells = game.cells.set 1 next }

def Game.bumpAtOnce (game: Game): Game := { game | cells = game.cells.set 1 (game.cells.getOr 1 0 + 1) }

def Game.start (game: Game): Game := if game.cells.getOr 1 0 == 0 then { game | cells = game.cells.set 1 7 } else game

def main (): {IO} () :=
  let game: Game := { cells = Array.replicate 4 0, turn = 3 }
  IO.print "${game.start.bump.bumpAtOnce.cells.getOr 1 0}"

def hundred: Array Nat := Array.replicate (count := 100) 0

test "a read in a let" := Game.bump.time { cells = hundred, turn = 3 } < 20

test "a read in an argument" := Game.bumpAtOnce.time { cells = hundred, turn = 3 } < 20

test "a read in a condition" := Game.start.time { cells = hundred, turn = 3 } < 20
