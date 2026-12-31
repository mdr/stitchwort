-- A record taken apart by a `match` and then read again as a whole, or through
-- the field that is changed: once the read is over it holds nothing, so the
-- change is in place (SW-9241; docs/codes/W-ARRAY-COPY.md).
import Std (Array, IO, Nat)

type Game = { cells: Array Nat, turn: Nat }

def Game.weigh (game: Game): Nat := game.cells.size + game.turn

def Game.bump (game: Game): Game := match game with
  | { cells, turn } =>
    let next := game.cells.getOr 1 0 + 1
    { cells = cells.set 1 next, turn }

def Game.store (game: Game): Game := match game with
  | { cells, turn } =>
    let next := game.weigh
    { cells = cells.set 1 next, turn }

def main (): {IO} () :=
  let game: Game := { cells = Array.replicate 4 0, turn = 3 }
  IO.print "${game.bump.store.cells.getOr 1 0}"

def hundred: Array Nat := Array.replicate (count := 100) 0

test "a read through the field" := Game.bump.time { cells = hundred, turn = 3 } < 20

test "a read of the whole" := Game.store.time { cells = hundred, turn = 3 } < 20
