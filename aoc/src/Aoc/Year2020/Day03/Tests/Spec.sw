--| Day 3's specification (Spec/Spec.sw) on the puzzle's example and the real
--| input.

namespace Aoc.Year2020.Day03.Tests
import Aoc.Year2020.Day03 (parseMap)
import Aoc.Year2020.Day03.Spec (..)
import Std (Result)

test "example, the spec" :=
  let map := parseMap example
  (part1Answer map, part2Answer map) == (7, 336)
test "real input, the spec" := (part1Answer inputMap.orFail, part2Answer inputMap.orFail) == (276, 7812180000)
