--| The real puzzle input (aoc/inputs/2020/day20.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day20.Tests
import Aoc.Year2020.Day20 (..)
import Std (Result, Text)

def input: Text := include "../../../../../inputs/2020/day20.txt"

test "real input, 144 tiles" := (parseJigsaw input).tiles.length == 144
test "real input, part 1" := (parseJigsaw input).cornerProduct == 66020135789767
test "real input, part 2" := ((parseJigsaw input).assemble).roughness == 1537
test "real input, the tiles are rectangles" := (parseJigsaw input).rectangular
