--| The real puzzle input (aoc/inputs/2024/day10.txt, committed), through
--| `include`: the answers are checked on it when the tests run.
namespace Aoc.Year2024.Day10.Tests
import Aoc.Year2024.Day10 (..)
import Std (Fail, Result, Text)

def inputMap: Result TopographicMap Text :=
  Fail.toResult (() => parseMap (include "../../../../../inputs/2024/day10.txt"))

test "real input, part 1" := solvePart1 inputMap.orFail == 461
test "real input, part 2" := solvePart2 inputMap.orFail == 875
test "real input, size" :=
  let map := inputMap.orFail
  (map.grid.rows.length, map.positions.length, map.trailheads.length) == (40, 1600, 175)

--| As the puzzle says, the real map has no impassable tiles.
test "real input, every tile has a height" := inputMap.orFail.grid.rows.all (.all .isSome)
