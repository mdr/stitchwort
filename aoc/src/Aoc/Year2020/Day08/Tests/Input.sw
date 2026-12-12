--| The real puzzle input (aoc/inputs/2020/day08.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day08.Tests
import Aoc.Year2020.Day08 (..)
import Std (Result, Text)

def input: Text := include "../../../../../inputs/2020/day08.txt"

test "real input, 626 instructions" := (parseProgram input).instructions.length == 626
test "real input, part 1" := solvePart1 (parseProgram input) == 1832
test "real input, part 2" := solvePart2 (parseProgram input) == 662
test "real input, exactly one repair terminates" :=
  let program := parseProgram input
  let code := program.code
  program.instructions.withIndex.filterMap code.terminatesRepaired.uncurry |> .length == 1
