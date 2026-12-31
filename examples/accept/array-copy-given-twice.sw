-- A value given twice to a function that has done with one before it changes the
-- other is changed in place, if the caller has no more use for it: no
-- W-ARRAY-COPY (SW-9258). Beside `array-copy-given-twice-kept.sw`.
import Std (Array, IO, Nat)

type Game = { cells: Array Nat, turn: Nat }

def pick (k: Nat) (old now: Game): Game := match k with
  | Zero =>
    let first := old.cells.getOr 1 0
    { now | cells = now.cells.set 1 (first + old.turn) }
  | Succ m => pick m old now

def pickSame (k: Nat) (game: Game): Game := pick k game game

def main (): {IO} () :=
  let after := pickSame 2 { cells = Array.replicate 3 7, turn = 3 }
  IO.print "${after.cells.toList}"
