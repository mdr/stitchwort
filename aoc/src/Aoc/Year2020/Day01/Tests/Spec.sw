--| Day 1's specification (Spec/Spec.sw) on the puzzle's example and the real
--| input: each has exactly one answer, the program's.

namespace Aoc.Year2020.Day01.Tests
import Aoc.Year2020.Day01 (parseEntries)
import Aoc.Year2020.Day01.Spec (..)
import Std (Result)

test "example, every pair and triple" :=
  let entries := parseEntries example
  (part1Answers entries, part2Answers entries) == ([514579], [241861950])
test "real input, every pair" := part1Answers inputEntries.orFail == [1016619]
test "real input, every triple" := part2Answers inputEntries.orFail == [218767230]
