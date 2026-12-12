--| The real puzzle input (aoc/inputs/2020/day14.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day14.Tests
import Aoc.Year2020.Day14 (..)
import Std (Result, Text)

def input: Text := include "../../../../../inputs/2020/day14.txt"

test "real input, 572 instructions" := (parseProgram input).instructions.length == 572
test "real input, part 1" := (parseProgram input).valueSum == 13496669152158
test "real input, part 2" := (parseProgram input).decodedSum == 3278997609887
