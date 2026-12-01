--| The real puzzle input (aoc/inputs/2018/day06.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2018.Day06.Tests
import Aoc.Year2018.Day06 (..)
import Std (Fail, NonEmptyList, Option, Result, Text)

def inputCoordinates: Result (NonEmptyList Location) Text :=
  Fail.toResult (() => parseCoordinates (include "../../../../../inputs/2018/day06.txt"))

test "real input, every line is a coordinate" := inputCoordinates.map .length == Ok 50
test "real input, part 1" := inputCoordinates.map solvePart1 == Ok (Some 4171)
test "real input, part 2" := trySolve2 (include "../../../../../inputs/2018/day06.txt") 10000 == Ok 39545
