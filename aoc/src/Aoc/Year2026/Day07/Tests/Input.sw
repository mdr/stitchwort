namespace Aoc.Year2026.Day07.Tests
import Aoc.Year2026.Day07 (..)
import Std (Text)

def input: Text := include "../../../../../inputs/2026/day07.txt"

test "real input, part 1" := trySolve1 input == Ok { x = 13456, y = 19556 }
