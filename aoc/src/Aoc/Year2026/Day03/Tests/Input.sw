--| The real puzzle input (aoc/inputs/2026/day03.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2026.Day03.Tests
import Std (Text)

def inputForest: Text := include "../../../../../inputs/2026/day03.txt"

test "real input, part 1" := trySolve1 inputForest == Ok 411
test "real input, part 2" := trySolve2 inputForest == Ok 2730
