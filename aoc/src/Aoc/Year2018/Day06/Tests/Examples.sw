--| Day 6's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day06.Tests
import Aoc.Year2018.Day06 (..)
import Std (Fail, Nat, Option, Result, Text)

--| The worked example, coordinates A to F: D's area is 9 and E's is 17, and
--| the largest finite area is E's, 17.
def example: Text := "1, 1\n1, 6\n8, 3\n3, 4\n5, 5\n8, 9\n"

def trySolve1 (input: Text): Result (Option Nat) Text := Fail.toResult (() => parseCoordinates input |> solvePart1)

test "part 1, the example" := trySolve1 example == Ok (Some 17)

def trySolve2 (input: Text) (limit: Nat): Result Nat Text :=
  Fail.toResult (() => parseCoordinates input |> solvePart2 (limit := limit))

--| The example's region, with total distance under 32, has 16 locations.
test "part 2, the example" := trySolve2 example 32 == Ok 16

--| A lone coordinate's box is just itself, and with a limit of 5 the region
--| is the diamond around it, almost all outside the box: that fails.
test "part 2 fails when the region may reach beyond the box" :=
  trySolve2 "3, 3\n" 5 == Err "the region may reach beyond the coordinates' bounding box"
