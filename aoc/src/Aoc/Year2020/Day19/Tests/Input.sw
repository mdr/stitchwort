--| The real puzzle input (aoc/inputs/2020/day19.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day19.Tests
import Aoc.Year2020.Day19 (..)
import Std (Result, Text)

def input: Text := include "../../../../../inputs/2020/day19.txt"

test "real input, 130 rules and 458 messages" :=
  let received := parseReceived input
  (received.rules.numbered.length, received.messages.length) == (130, 458)
test "real input, the rules are productive in both parts" :=
  let received := parseReceived input
  received.rules.productive && received.withLoops.rules.productive
test "real input, part 1" := (parseReceived input).matchingCount == 182
test "real input, part 2" := (parseReceived input).withLoops.matchingCount == 334
