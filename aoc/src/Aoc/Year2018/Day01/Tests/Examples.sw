--| Day 1's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day01.Tests
import Aoc.Year2018.Day01 (..)
import Std (Fail, Int, List, NonEmptyList, Result, Text)

--| The worked example: +1, -2, +3, +1 results in 3.
def example: Text := """
  +1
  -2
  +3
  +1
  """

-- Part 1 on lists of changes, apart from parsing: the puzzle's examples,
-- all from a frequency of 0.
test "part 1, worked example" := solvePart1 [1, -2, 3, 1] == 3
test "part 1, +1, +1, +1" := solvePart1 [1, 1, 1] == 3
test "part 1, +1, +1, -2" := solvePart1 [1, 1, -2] == 0
test "part 1, -1, -2, -3" := solvePart1 [-1, -2, -3] == -6

-- Part 1 from the example's text, through parsing.
test "part 1, worked example from text" := tryParseChanges example |> .map solvePart1 == Ok 3

-- Part 2: the puzzle's examples, all from a frequency of 0.
test "part 2, worked example" := solvePart2 [1, -2, 3, 1] == Some 2
test "part 2, +1, -1" := solvePart2 [1, -1] == Some 0
test "part 2, +3, +3, +4, -2, -4" := solvePart2 [3, 3, 4, -2, -4] == Some 10
test "part 2, -6, +3, +8, +5, -6" := solvePart2 [-6, 3, 8, 5, -6] == Some 5
test "part 2, +7, +7, -2, -7, -4" := solvePart2 [7, 7, -2, -7, -4] == Some 14
test "part 2, never repeats" := solvePart2 [1] == None

test "parse the worked example" := tryParseChanges example == Ok [1, -2, 3, 1]
test "parse without a final line break" := tryParseChanges "-1\n-2\n-3" == Ok [-1, -2, -3]
test "parse a larger change" := tryParseChanges "+15\n-14" == Ok [15, -14]
test "a line that isn't a change fails" := (tryParseChanges "+1\nabc\n+3").isOk == False
test "no changes fails" := (tryParseChanges "").isOk == False

-- One pass through the changes: its net change, and its lowest and highest
-- frequencies, counting the starting 0.
def pass (changes: NonEmptyList Int): (Int, Int, Int) :=
  let pass := Pass.ofChanges changes
  (pass.net, pass.lowest, pass.highest)

test "pass, worked example" := pass [1, -2, 3, 1] == (3, -1, 3)
test "pass, +1, -1" := pass [1, -1] == (0, 0, 1)
test "pass, +3, +3, +4, -2, -4" := pass [3, 3, 4, -2, -4] == (4, 0, 10)
test "pass, -6, +3, +8, +5, -6" := pass [-6, 3, 8, 5, -6] == (4, -6, 10)
test "pass, +7, +7, -2, -7, -4" := pass [7, 7, -2, -7, -4] == (1, 0, 14)
test "pass, descending" := pass [-1, -2, -3] == (-6, -6, 0)

-- How many passes to check. The first pass after them is the first whose
-- range is clear of the first pass's.
def passesFor (pass: Pass): Nat := pass.passesToCheck

test "passes to check, worked example" := passesFor { net = 3, lowest = -1, highest = 3 } == 2
test "passes to check, +3, +3, +4, -2, -4" := passesFor { net = 4, lowest = 0, highest = 10 } == 3
test "passes to check, -6, +3, +8, +5, -6" := passesFor { net = 4, lowest = -6, highest = 10 } == 5
test "passes to check, +7, +7, -2, -7, -4" := passesFor { net = 1, lowest = 0, highest = 14 } == 15
test "passes to check, range a multiple of net" := passesFor { net = 5, lowest = 0, highest = 10 } == 3
test "passes to check, descending" := passesFor { net = -6, lowest = -6, highest = 0 } == 2
test "passes to check, no net change" := passesFor { net = 0, lowest = 0, highest = 1 } == 1

-- Part 2 by the repeat lines: the same examples, then a repeat inside the
-- first pass, a falling net change, lines that never meet, and a climb the
-- search would take twenty million steps over.
test "part 2 modular, worked example" := solvePart2Modular [1, -2, 3, 1] == Some 2
test "part 2 modular, +1, -1" := solvePart2Modular [1, -1] == Some 0
test "part 2 modular, +3, +3, +4, -2, -4" := solvePart2Modular [3, 3, 4, -2, -4] == Some 10
test "part 2 modular, -6, +3, +8, +5, -6" := solvePart2Modular [-6, 3, 8, 5, -6] == Some 5
test "part 2 modular, +7, +7, -2, -7, -4" := solvePart2Modular [7, 7, -2, -7, -4] == Some 14
test "part 2 modular, never repeats" := solvePart2Modular [1] == None
test "part 2 modular, repeat inside the first pass" := solvePart2Modular [3, -3, 5] == Some 0
test "part 2 modular, falling net change" := solvePart2Modular [-2, 5, -6] == Some 0
test "part 2 modular, lines never meet" := solvePart2Modular [1, 3] == None
test "part 2 modular, a long climb" := solvePart2Modular [10000000, -9999999] == Some 10000000
