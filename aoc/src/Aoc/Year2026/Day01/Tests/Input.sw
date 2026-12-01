--| The real puzzle input (aoc/inputs/2026/day01.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2026.Day01.Tests
import Aoc.Year2026.Day01 (..)
import Std (Fail, List, Result, Text)

def inputIds: Text := include "../../../../../inputs/2026/day01.txt"

test "real input, part 1" := Fail.toResult (() => parseIds inputIds |> solvePart1) == Ok 39288496
test "real input, part 2" := Fail.toResult (() => parseIds inputIds |> solvePart2) == Ok 102181716
