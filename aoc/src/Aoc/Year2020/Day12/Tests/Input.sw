--| The real puzzle input (aoc/inputs/2020/day12.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day12.Tests
import Aoc.Year2020.Day12 (..)
import Std (Result, Text)

def input: Text := include "../../../../../inputs/2020/day12.txt"

test "real input, 783 instructions" := (parseRoute input).instructions.length == 783
test "real input, part 1" := (parseRoute input).shipDistance == 415
test "real input, part 2" := (parseRoute input).waypointDistance == 29401
