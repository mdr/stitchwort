--| Day 7's specification (Spec/Spec.sw) on the puzzle's examples and the
--| real input. Part 1's spec is a proposition, so only part 2 runs.

namespace Aoc.Year2020.Day07.Tests
import Aoc.Year2020.Day07 (Rules, parseRules)
import Aoc.Year2020.Day07.Spec (..)
import Std (Option, Result)

test "example, the spec's part 2" := bagsWithin ((parseRules example).all) 10 shinyGold == Some 32
test "second example, the spec's part 2, deep enough" :=
  (bagsWithin ((parseRules example2).all) 6 shinyGold, bagsWithin ((parseRules example2).all) 7 shinyGold)
    == (None, Some 126)
test "real input, the spec's part 2" := bagsWithin ((parseRules input).all) 30 shinyGold == Some 220149
