--| The real puzzle input (aoc/inputs/2025/day07.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2025.Day07.Tests
import Aoc.Year2025.Day07 (..)

test "real input, part 1" := solvePart1 (parseManifold (include "../../../../../inputs/2025/day07.txt").lines) == 1594
test "real input, part 2" :=
  solvePart2 (parseManifold (include "../../../../../inputs/2025/day07.txt").lines) == 15650261281478
