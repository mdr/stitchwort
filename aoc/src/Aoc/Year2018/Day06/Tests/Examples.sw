--| Day 6's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day06.Tests
import Aoc.Year2018.Day06 (..)
import Std (Fail, Nat, Option, Result, Text)

--| The worked example, coordinates A to F: D's area is 9 and E's is 17, and
--| the largest finite area is E's, 17.
def example: Text := "1, 1\n1, 6\n8, 3\n3, 4\n5, 5\n8, 9\n"

def trySolve1 (input: Text): Result (Option Nat) Text := Fail.toResult (() => parseCoordinates input |> solvePart1)

test "part 1, the example" := trySolve1 example == Ok (Some 17)

--| A coordinate listed twice ties with itself everywhere and owns nothing:
--| a finite area of 0, which is the largest when every other area is infinite.
test "part 1 is 0 when the only finite area is empty" := trySolve1 "0, 0\n0, 0\n" == Ok (Some 0)

def trySolve2 (input: Text) (limit: Nat): Result Nat Text :=
  Fail.toResult (() => parseCoordinates input |> solvePart2 (limit := limit))

--| The example's region, with total distance under 32, has 16 locations.
test "part 2, the example" := trySolve2 example 32 == Ok 16

--| A lone coordinate's box is just itself, and with a limit of 5 the region
--| is the diamond around it, almost all outside the box: that fails.
test "part 2 fails when the region may reach beyond the box" :=
  trySolve2 "3, 3\n" 5 == Err "the region may reach beyond the coordinates' bounding box"

--| Coordinates at the four corners of a 20 by 20 box with a plus of five in
--| the middle: every area but the plus's centre reaches the edge, so the
--| answer is the centre's 1. Dropping only the edge locations, and still
--| counting their owners' inside locations, gives a corner's 28 instead (a
--| bug seen in the community's solutions).
test "part 1 counts no part of an infinite area" :=
  trySolve1 "0, 0\n20, 0\n0, 20\n20, 20\n10, 10\n12, 10\n8, 10\n10, 12\n10, 8\n" == Ok (Some 1)

--| Two coordinates whose region, with the puzzle's limit, spreads far beyond
--| their tiny box: counting only the box would be wrong, so it fails.
test "part 2 fails rather than count only a too-small box" :=
  trySolve2 "0, 0\n1, 1\n" 10000 == Err "the region may reach beyond the coordinates' bounding box"
