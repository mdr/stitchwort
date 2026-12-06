namespace Aoc.Year2026.Day06.Tests
import Aoc.Year2026.Day06 (..)
import Std (Text)

def inputManual: Text := include "../../../../../inputs/2026/day06.txt"

test "real input, part 1" := trySolve1 inputManual == Ok 1347
test "real input, part 2" := trySolve2 inputManual anchors (LightId 2026) == Ok (33, 41)
