--| The real puzzle input (aoc/inputs/2026/day04.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2026.Day04.Tests
import Std (Text)

def inputBarcodes: Text := include "../../../../../inputs/2026/day04.txt"

test "real input, part 1" := trySolve1 inputBarcodes == Ok 7984
test "real input, part 2" := trySolve2 inputBarcodes == Ok 1999
