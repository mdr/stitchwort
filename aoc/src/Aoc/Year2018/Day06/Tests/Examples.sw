--| Day 6's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day06.Tests
import Aoc.Year2018.Day06 (..)
import Std (Fail, Nat, Option, Result, Text)

--| The worked example, coordinates A to F: D's area is 9 and E's is 17, and
--| the largest finite area is E's, 17.
def example: Text := "1, 1\n1, 6\n8, 3\n3, 4\n5, 5\n8, 9\n"

def trySolve1 (input: Text): Result (Option Nat) Text := Fail.toResult (() => parseCoordinates input |> solvePart1)

test "part 1, the example" := trySolve1 example == Ok (Some 17)
