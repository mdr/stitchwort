namespace Aoc.Year2026.Day09.Tests
import Aoc.Year2026.Day09 (..)
import Std (Fail, Nat, Result, Text)

def example: Text := "...#..\n......\nF...F.\nL..7..\n......\n...#..\n"

def tiny: Text := "F-7\n|#|\nL-J\n"

def larger: Text :=
  "..........\n.|.F..|...\n..|....-..\n...L.F-..J\nL...#...-.\n.....-...|\n..7#L..|..\n|.........\n..||..-.-.\n..........\n"

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => Board.parse input |> solvePart1)

test "the first example takes 290521 microseconds" := trySolve1 example == Ok 290521
test "the tiny board takes 50104 microseconds" := trySolve1 tiny == Ok 50104
test "the larger board takes 1853455 microseconds" := trySolve1 larger == Ok 1853455
