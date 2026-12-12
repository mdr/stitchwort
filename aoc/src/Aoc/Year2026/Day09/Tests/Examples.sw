namespace Aoc.Year2026.Day09.Tests
import Aoc.Year2026.Day09 (..)
import Aoc.Common (Grid, Position)
import Std (Fail, Map, Nat, Result, Text)

def example: Text := """
  ...#..
  ......
  F...F.
  L..7..
  ......
  ...#..
  """

def tiny: Text := """
  F-7
  |#|
  L-J
  """

def larger: Text := """
  ..........
  .|.F..|...
  ..|....-..
  ...L.F-..J
  L...#...-.
  .....-...|
  ..7#L..|..
  |.........
  ..||..-.-.
  ..........
  """

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseBoard input |> solvePart1)

test "the first example takes 290521 microseconds" := trySolve1 example == Ok 290521
test "the tiny board takes 50104 microseconds" := trySolve1 tiny == Ok 50104
test "the larger board takes 1853455 microseconds" := trySolve1 larger == Ok 1853455
test "a trace pointing off the board isn't counted" := trySolve1 "-" == Ok 0

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseBoard input |> solvePart2)

test "the first example repaired takes 662985 microseconds" := trySolve2 example == Ok 662985
test "the tiny board is already a loop" := trySolve2 tiny == Ok 50104
test "the larger board repaired takes 2663193 microseconds" := trySolve2 larger == Ok 2663193

def tileTableAgrees (input: Text): Result Bool Text := Fail.toResult (() =>
  let board := parseBoard input |> Board.ofGrid
  board.grid.positions.all (position => board.tileAt position == board.grid.at position))

test "a board's tile table reads the same as its grid" := tileTableAgrees larger == Ok True

def sideways: Map Position Shape :=
  [
    ({ row = 0, column = 0 }, DownLeft),
    ({ row = 0, column = 1 }, DownLeft),
    ({ row = 1, column = 0 }, UpRight),
    ({ row = 1, column = 1 }, UpLeft)
  ].toMap

test "a ring that doesn't close at its start isn't a loop" := !isSingleLoop sideways

def ragged: Grid Tile :=
  Grid.of [[Obstruction], [Obstruction, Damaged, Trace DownLeft], [Obstruction, Trace UpRight, Trace UpLeft]]

test "rows longer than the first still count" :=
  Fail.toResult (() => solvePart1 ragged) == Ok 56096 ∧ Fail.toResult (() => solvePart2 ragged) == Ok 56096
