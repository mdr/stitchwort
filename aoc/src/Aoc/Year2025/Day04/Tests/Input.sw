--| The real puzzle input (aoc/inputs/2025/day04.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2025.Day04.Tests
import Aoc.Year2025.Day04 (..)
import Std (Fail)

test "real input, part 1" :=
  let grid := (parseGrid (include "../../../../../inputs/2025/day04.txt").lines).orFail
  solvePart1 grid == 1397
test "real input, part 2" :=
  let grid := (parseGrid (include "../../../../../inputs/2025/day04.txt").lines).orFail
  solvePart2 grid == 8758
