--| The real puzzle input (aoc/inputs/2021/day12.txt, committed), through
--| `include`: the answers are checked on it when the tests run.
namespace Aoc.Year2021.Day12.Tests
import Aoc.Year2021.Day12 (..)
import Std (Fail, List, Text)

def inputPassages: Result (List Passage) Text :=
  Fail.toResult (() => parsePassages (include "../../../../../inputs/2021/day12.txt"))

test "real input, part 1" := solvePart1 inputPassages.orFail == 3510
test "real input, part 2" := solvePart2 inputPassages.orFail == 122880
