--| The real puzzle input (inputs/2018/day02.txt), through `include`.
namespace Aoc.Year2018.Day02.Tests
import Aoc.Year2018.Day02 (..)
import Std (Fail, List, Result, Text)

def inputBoxIds: Result (List BoxId) Text :=
  Fail.toResult (() => parseBoxIds (include "../../../../../inputs/2018/day02.txt"))

test "real input, part 1" := inputBoxIds.map solvePart1 == Ok 7350
test "real input, part 2" := inputBoxIds.map solvePart2 == Ok (Some "wmlnjevbfodamyiqpucrhsukg")
