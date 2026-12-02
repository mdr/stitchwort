--| The real puzzle input (aoc/inputs/2026/day02.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2026.Day02.Tests
import Aoc.Year2026.Day02 (..)
import Std (Fail, Result, Text)

def inputProgram: Text := include "../../../../../inputs/2026/day02.txt"

test "real input, part 1" := trySolve1 inputProgram == Ok 3341
test "real input, part 2" := trySolve2 inputProgram == Ok 5497
