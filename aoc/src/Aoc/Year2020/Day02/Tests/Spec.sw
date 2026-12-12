--| Day 2's specification (Spec/Spec.sw) on the puzzle's example and the real
--| input.

namespace Aoc.Year2020.Day02.Tests
import Aoc.Year2020.Day02 (parseEntries)
import Aoc.Year2020.Day02.Spec (..)
import Std (Result)

test "example, the spec" :=
  let entries := parseEntries example
  (part1Answer entries, part2Answer entries) == (2, 1)
test "real input, the spec" := (part1Answer inputEntries.orFail, part2Answer inputEntries.orFail) == (603, 404)
