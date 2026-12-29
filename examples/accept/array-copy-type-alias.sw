-- expect-warning: W-ARRAY-COPY
-- A parameter whose type is another name for a record with an array: the
-- call copies the record's array when the record is used again, as it does
-- where the type is written out (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Game = { cells: Array Nat, turn: Nat }

def Board: Type := Game

def put (board: Board) (i: Nat): Board := match board with | { cells, turn } => { cells = cells.set i 1, turn }

def putAndBefore (board: Board) (i: Nat): (Board, Board) := (put board i, board)
