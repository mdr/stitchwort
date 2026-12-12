--| Day 6's puzzle examples, and the parser's errors.

namespace Aoc.Year2020.Day06.Tests
import Aoc.Year2020.Day06 (..)
import Std (Fail, List, Result, Text)

def parsed (input: Text): Result (List Group) Text := Fail.toResult (() => parseGroups input)

def example: Text := """
  abc

  a
  b
  c

  ab
  ac

  a
  a
  a
  a

  b
  """

test "example, the groups" := (parseGroups example).map (.people.length) == [1, 3, 2, 4, 1]
test "example, anyone" :=
  (parseGroups example).map (.anyone.toList) == ["abc".toList, "abc".toList, "abc".toList, ['a'], ['b']]
test "example, everyone" := (parseGroups example).map (.everyone.toList) == ["abc".toList, [], ['a'], ['a'], ['b']]
test "example, part 1" := solvePart1 (parseGroups example) == 11
test "example, part 2" := solvePart2 (parseGroups example) == 6

test "a person's answers are a set" := (parseGroups "abca").map (.anyone.size) == [3]
test "a final line break" :=
  let groups := parseGroups "ab\nac\n"
  (solvePart1 groups, solvePart2 groups) == (3, 1)
test "windows line breaks" :=
  let groups := parseGroups "ab\r\nac\r\n\r\na\r\n"
  (solvePart1 groups, solvePart2 groups) == (4, 2)

test "not a question" :=
  parsed "ab\nA"
    == Err "line 2, column 1: expected a question, 'a' to 'z', a blank line or the end of the input, got 'A'"
test "a blank line of spaces and tabs between groups, blank lines after" :=
  (parsed "ab\n \t\nac\n\n\n").map (groups => (groups.length, solvePart1 groups)) == Ok (2, 4)
test "a blank line before the first group" :=
  parsed "\nab" == Err "line 1, column 1: expected a question, 'a' to 'z', got the end of the line"
test "two blank lines between groups" :=
  parsed "ab\n\n\nac" == Err "line 3, column 1: expected a question, 'a' to 'z', got the end of the line"
test "a space in a line" :=
  parsed "ab cd"
    == Err "line 1, column 3: expected a question, 'a' to 'z', the end of the line or a blank line, got ' '"
