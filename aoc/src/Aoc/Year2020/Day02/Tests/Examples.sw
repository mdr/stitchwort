--| Day 2's tests: the example from the puzzle and unit tests.
--
-- Kept apart from the program, so `stitchwort run Aoc.Year2020.Day02.main`
-- doesn't check them.

namespace Aoc.Year2020.Day02.Tests
import Aoc.Year2020.Day02 (..)
import Std (Fail, List, Result, Text)

def example: Text := """
  1-3 a: abcde
  1-3 b: cdefg
  2-9 c: ccccccccc
  """

def parsed (input: Text): Result (List Entry) Text := Fail.toResult (() => parseEntries input)

test "example" :=
  let entries := parseEntries example
  (solvePart1 entries, solvePart2 entries) == (2, 1)
test "example, part 1, entry by entry" := (parseEntries example).map Entry.validByCount == [True, False, True]
test "example, part 2, entry by entry" := (parseEntries example).map Entry.validByPosition == [True, False, False]
test "an entry parsed" :=
  parseEntries "13-14 f: ffffffffnfffvv" == [{ low = 13, high = 14, letter = 'f', password = "ffffffffnfffvv" }]
test "an uppercase letter" := parsed "1-3 A: abc" == Err "line 1, column 5: expected a lowercase letter, got 'A'"
test "a missing password" := parsed "1-3 a: " == Err "line 1, column 8: expected a password, got the end of the line"
test "a space in the password" := parsed "1-3 a: ab c" == Err "line 1, column 10: expected the end of the line, got ' '"

def policy (low high: Nat) (password: Text): Entry := { low, high, letter = 'a', password }

test "part 2 counts from 1" :=
  (policy (low := 1) (high := 2) "ab").validByPosition ∧ not (policy (low := 0) (high := 1) "ba").validByPosition
test "part 2, both positions hold the letter" := not (policy (low := 1) (high := 2) "aa").validByPosition
test "part 2, a position past the end" :=
  (policy (low := 1) (high := 5) "ab").validByPosition ∧ not (policy (low := 4) (high := 5) "ab").validByPosition
test "part 2, the same position twice" := not (policy (low := 1) (high := 1) "a").validByPosition
test "part 1, the bounds are inclusive" :=
  (policy (low := 2) (high := 2) "aab").validByCount ∧ not (policy (low := 3) (high := 4) "aab").validByCount
