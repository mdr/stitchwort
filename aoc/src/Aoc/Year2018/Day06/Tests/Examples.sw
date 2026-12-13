--| Day 6's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day06.Tests
import Aoc.Common (Box, YDown)
import Aoc.Year2018.Day06 (..)
import Std (Fail, Nat, Option, Result, Text)

--| The worked example, coordinates A to F: D's area is 9 and E's is 17, and
--| the largest finite area is E's, 17.

def example: Text := """
  1, 1
  1, 6
  8, 3
  3, 4
  5, 5
  8, 9
  """

def trySolve1 (input: Text): Result (Option Nat) Text := Fail.toResult (() => parseCoordinates input |> solvePart1)

test "part 1, the example" := trySolve1 example == Ok (Some 17)

--| A coordinate listed twice ties with itself everywhere and owns nothing:
--| a finite area of 0, which is the largest when every other area is infinite.
test "part 1 is 0 when the only finite area is empty" := trySolve1 "0, 0\n0, 0\n" == Ok (Some 0)

def trySolve2 (input: Text) (limit: Nat): Result Nat Text :=
  Fail.toResult (() => parseCoordinates input |> solvePart2 (limit := limit))

--| The example's region, with total distance under 32, has 16 locations.
test "part 2, the example" := trySolve2 example 32 == Ok 16

--| A lone coordinate's region with a limit of 5 is the diamond of radius 4
--| around it, 2 × 4 × 5 + 1 = 41 locations, almost all outside the
--| coordinates' box (just the coordinate itself).
test "part 2 counts a region beyond the coordinates' box" := trySolve2 "3, 3\n" 5 == Ok 41

def plusInTheBox: Text := """
  0, 0
  20, 0
  0, 20
  20, 20
  10, 10
  12, 10
  8, 10
  10, 12
  10, 8
  """

--| Coordinates at the four corners of a 20 by 20 box with a plus of five in
--| the middle: every area but the plus's centre reaches the edge, so the
--| answer is the centre's 1. Dropping only the edge locations, and still
--| counting their owners' inside locations, gives a corner's 28 instead (a
--| bug seen in the community's solutions).
test "part 1 counts no part of an infinite area" := trySolve1 plusInTheBox == Ok (Some 1)

--| Two coordinates whose region, with the puzzle's limit, spreads far beyond
--| their tiny box. By hand: a column's total is 2k + 1 for exactly two
--| columns (x = -k and x = 1 + k), for each k from 0, and the same for rows,
--| so the region is 4 times the pairs (a, b) with (2a + 1) + (2b + 1) <
--| 10000, that is a + b ≤ 4998: 4 × 4999 × 5000 / 2 = 49,990,000 (also
--| counted by brute force outside Stitchwort).
test "part 2 counts a region far beyond the coordinates' box" := trySolve2 "0, 0\n1, 1\n" 10000 == Ok 49990000

--| How many of a box's locations have a total distance under `limit`,
--| counted one by one: the answer when the box holds the whole region.
def countInBox (input: Text) (limit: Nat) (box: Box YDown): Result Nat Text := Fail.toResult (() =>
  let coordinates := parseCoordinates input
  box.locations.count (location => coordinates.toList.sumBy (.distance location) < limit))

--| The same two coordinates with a limit of 30, counted directly over a
--| box well beyond the region (no location with |x| or |y| over 15 is in
--| it): 4 times the pairs with a + b ≤ 13, 420.
test "part 2 matches a direct count over a large enough box" :=
  let box: Box YDown := { low = { x = -20, y = -20 }, high = { x = 21, y = 21 } }
  trySolve2 "0, 0\n1, 1\n" 30 == Ok 420 && countInBox "0, 0\n1, 1\n" 30 box == Ok 420
