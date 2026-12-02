--| Day 2's tests: the examples from the puzzle.

namespace Aoc.Year2026.Day02.Tests
import Aoc.Year2026.Day02 (..)
import Std (Fail, Result, Text)

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseProgram input |> solvePart1)

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseProgram input |> solvePart2)

test "part 1, the worked example" := trySolve1 "obbvb\n" == Ok 16
test "part 1, each colour once in order" := trySolve1 "roygbv\n" == Ok 11
test "part 1, each colour once in reverse" := trySolve1 "vbgyor\n" == Ok 30
test "part 1, violet six times" := trySolve1 "vvvvvv\n" == Ok 35
test "part 2, the worked example" := trySolve2 "rybryb\n" == Ok 32
test "part 2, violet three times" := trySolve2 "vrvbvg\n" == Ok 33
test "part 2, groovy" := trySolve2 "groovyyoyo\n" == Ok 55
test "part 2, each colour three times" := trySolve2 "roygbvroygbvroygbv\n" == Ok 103
test "a letter that isn't a colour fails" := !(trySolve1 "rox\n").isOk
