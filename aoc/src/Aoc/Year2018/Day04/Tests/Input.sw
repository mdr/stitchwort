--| The real puzzle input (aoc/inputs/2018/day04.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2018.Day04.Tests
import Aoc.Year2018.Day04 (..)
import Std (Fail, List, Result, Text)

def input: Text := include "../../../../../inputs/2018/day04.txt"

test "real input, part 1" := Fail.toResult (() => parseRecords input |> reconstructNaps |> solvePart1) == Ok 36898
test "real input, part 2" := Fail.toResult (() => parseRecords input |> reconstructNaps |> solvePart2) == Ok 80711
