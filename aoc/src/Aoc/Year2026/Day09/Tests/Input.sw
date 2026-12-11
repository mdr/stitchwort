namespace Aoc.Year2026.Day09.Tests
import Aoc.Year2026.Day09 (..)
import Std (Text)

def input: Text := include "../../../../../inputs/2026/day09.txt"

test "real input, part 1" := trySolve1 input == Ok 7991196083
test "real input, part 2" := trySolve2 input == Ok 8684207471
