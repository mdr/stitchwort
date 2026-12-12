--| The real puzzle input (aoc/inputs/2020/day09.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day09.Tests
import Aoc.Year2020.Day09 (..)
import Std (Option, Result, Text)

def input: Text := include "../../../../../inputs/2020/day09.txt"

test "real input, 1000 numbers" := (parseData input).numbers.length == 1000
test "real input, part 1" := (parseData input).firstInvalid 25 == Some 373803594
test "real input, part 2" :=
  let data := parseData input
  (data.firstInvalid 25 |> .flatMap data.weakness) == Some 51152360
