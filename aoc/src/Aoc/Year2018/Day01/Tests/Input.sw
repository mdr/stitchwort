--| The real puzzle input (inputs/2018/day01.txt), through `include`.
namespace Aoc.Year2018.Day01.Tests
import Aoc.Year2018.Day01 (..)
import Std (Fail, Int, List, NonEmptyList, Result, Text)

def inputChanges: Result (NonEmptyList Int) Text := tryParseChanges (include "../../../../../inputs/2018/day01.txt")

test "real input, part 1" := inputChanges.map solvePart1 == Ok 582

test "real input, part 2" := inputChanges.map solvePart2 == Ok (Some 488)

test "real input, part 2 by the repeat lines" := inputChanges.map solvePart2Modular == Ok (Some 488)
