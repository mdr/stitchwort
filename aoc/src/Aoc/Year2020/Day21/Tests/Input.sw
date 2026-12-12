--| The real puzzle input (aoc/inputs/2020/day21.txt, committed), through
--| `include`: the answers are checked on it when the tests run, and editing
--| the input reruns exactly these tests.
namespace Aoc.Year2020.Day21.Tests
import Aoc.Year2020.Day21 (..)
import Std (Option, Result, Text)

def input: Text := include "../../../../../inputs/2020/day21.txt"

test "real input, 40 foods" := (parseFoods input).foods.length == 40
test "real input, part 1" := (parseFoods input).safeAppearances == 2380
test "real input, part 2" :=
  (parseFoods input).dangerousList == Some "ktpbgdn,pnpfjb,ndfb,rdhljms,xzfj,bfgcms,fkcmf,hdqkqhh"
