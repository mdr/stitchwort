--| Day 4's specification (Spec/Spec.sw) on the puzzle's examples and the
--| real input.

namespace Aoc.Year2020.Day04.Tests
import Aoc.Year2020.Day04 (Passport, parsePassports)
import Aoc.Year2020.Day04.Spec (..)
import Std (List, Result, Text)

test "example, the spec" :=
  let passports := parsePassports example
  (part1Answer passports, part2Answer passports) == (2, 2)
test "part 2's examples, the spec" :=
  let invalid := parsePassports invalidExample
  let valid := parsePassports validExample
  ((part1Answer invalid, part2Answer invalid), (part1Answer valid, part2Answer valid)) == ((4, 0), (4, 4))
test "real input, the spec" := (part1Answer inputPassports.orFail, part2Answer inputPassports.orFail) == (200, 116)
