-- The record literal's type is only worked out from its field names, once
-- nothing else says it. The `match` on what is found in `game.boards` waits
-- for that, and then for the row of the call it is on, which has no
-- abilities (SW-8702).
import Std (List)

type Game = { draws: List Nat, boards: List (List Nat) }

def made (make: () → a): a := make ()

def firstFull: Nat :=
  let game := made (() => { draws = [1], boards = [[1]] })
  match game.boards.withIndex.find (((_, board)) => board.length == 1) with
    | Some (index, _) => index + 1
    | None => 0

theorem firstFullExample: firstFull = 1 := byComputing
