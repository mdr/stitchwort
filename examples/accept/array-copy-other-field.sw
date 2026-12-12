-- Reading another field of the record after the change holds nothing of the
-- changed array: the runtime takes each field out of an unshared record on
-- its own. So a record updated with `{ game | … }` or rebuilt from its own
-- fields is in place, whichever field comes first (SW-6658;
-- docs/proposals/arrays.md §6.6, docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Game = { cells: Array Nat, turn: Nat }

type Marked = { cells: Array Nat, mark: Nat }

-- The changed field comes first, so `game.turn` is read after the change.
def Game.mark (game: Game) (i: Nat): Game := { game | cells = game.cells.set i game.turn }

def Marked.put (marked: Marked) (i value: Nat): Marked := { cells = marked.cells.set i value, mark = marked.mark }

def main(): {IO} () :=
  let game: Game := { cells = Array.replicate 4 0, turn = 3 }
  let marked: Marked := { cells = Array.replicate 4 0, mark = 5 }
  IO.print (if (game.mark 1).turn + (marked.put 1 2).mark = 8 then "ok" else "wrong")

def hundred: Array Nat := Array.replicate (count := 100) 0

theorem markInPlace: Game.mark.time { cells = hundred, turn = 3 } 1 = 5 := byComputing

theorem putInPlace: Marked.put.time { cells = hundred, mark = 3 } 1 2 = 4 := byComputing
