--| The real puzzle input (aoc/inputs/2018/day05.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2018.Day05.Tests
import Aoc.Year2018.Day05 (..)
import Std (Fail, Option, Result, Text)

def inputPolymer: Result Polymer Text :=
  Fail.toResult (() => parsePolymer (include "../../../../../inputs/2018/day05.txt"))

test "real input, part 1" := inputPolymer.map solvePart1 == Ok 10878
test "real input, part 2" := inputPolymer.map solvePart2 == Ok (Some 6874)
