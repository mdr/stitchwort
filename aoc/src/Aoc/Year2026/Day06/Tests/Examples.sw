namespace Aoc.Year2026.Day06.Tests
import Aoc.Year2026.Day06 (..)
import Std (Fail, Result, Text)

def example: Text := "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3\n"

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => (parseManual input |> solvePart1).value)

test "the example's middle light is 6" := trySolve1 example == Ok 6
test "four lights in a square have no middle" :=
  trySolve1 "1-2,3\n4-2,3\n" == Err "a square of side 2 has no middle light"
test "three lights don't make a square" := trySolve1 "1-2\n2-3\n" == Err "3 lights don't make a square"
