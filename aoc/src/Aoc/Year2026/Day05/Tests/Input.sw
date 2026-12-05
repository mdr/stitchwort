namespace Aoc.Year2026.Day05.Tests
import Std (Text)

def inputButtons: Text := include "../../../../../inputs/2026/day05.txt"

test "real input, part 1" := trySolve1 inputButtons == Ok 19096
test "real input, part 2" := trySolve2 inputButtons == Ok 40829482
