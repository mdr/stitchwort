--| Day 2's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day02.Tests
import Aoc.Year2018.Day02 (..)
import Aoc.Year2018.Day02.Spec (..)
import Std (Fail, List, Map, Result, Text)

def tryParseBoxIds (input: Text): Result (List BoxId) Text := Fail.toResult (() => parseBoxIds input)

--| The worked example: 4 IDs have a letter exactly twice (`bababc`,
--| `abbcde`, `aabcdd`, `abcdee`) and 3 have one exactly three times
--| (`bababc`, `abcccd`, `ababab`), so the checksum is 4 × 3 = 12.
def example: Text := """
  abcdef
  bababc
  abbcde
  abcccd
  aabcdd
  abcdee
  ababab
  """

test "part 1, the example" := tryParseBoxIds example |> .map solvePart1 == Ok 12

test "abcdef has no letter twice or three times" :=
  ¬{ letters = "abcdef" }.hasLetterTimes 2 ∧ ¬{ letters = "abcdef" }.hasLetterTimes 3
test "bababc has a letter twice and one three times" :=
  { letters = "bababc" }.hasLetterTimes 2 ∧ { letters = "bababc" }.hasLetterTimes 3
test "aabcdd has letters twice" := { letters = "aabcdd" }.hasLetterTimes 2
test "ababab has letters three times, none twice" :=
  { letters = "ababab" }.hasLetterTimes 3 ∧ ¬{ letters = "ababab" }.hasLetterTimes 2

test "parse, one ID per line" := tryParseBoxIds "ab\ncd" == Ok [{ letters = "ab" }, { letters = "cd" }]
test "parse, a capital is refused" := !(tryParseBoxIds "aB").isOk

--| The puzzle's example for part 2: `fghij` and `fguij` differ only at the
--| third letter.
def examplePart2: Text := """
abcde
fghij
klmno
pqrst
fguij
axcye
wvxyz
"""

test "part 2, the example" := tryParseBoxIds examplePart2 |> .map solvePart2 == Ok (Some "fgij")
test "part 2, IDs two apart don't match" := tryParseBoxIds "abcde\naxcye" |> .map solvePart2 == Ok None
test "part 2, a duplicate ID doesn't match" := tryParseBoxIds "abc\nabc" |> .map solvePart2 == Ok None
test "templates blank each position in turn" :=
  { letters = "ab" }.templates == [{ slots = [None, Some 'b'] }, { slots = [Some 'a', None] }]
test "fghij with a blank at 2 is fg_ij" :=
  { letters = "fghij" }.templateWithBlankAt 2 == { slots = [Some 'f', Some 'g', None, Some 'i', Some 'j'] }
test "groupByMulti files each element under all its keys, in list order" :=
  groupByMulti [1, 2, 3] (n => [n % 2, 10]) == Map.fromList [(0, [2]), (1, [1, 3]), (10, [1, 2, 3])]
test "part 2, a duplicate ID apart from its copy doesn't match" :=
  tryParseBoxIds "abc\nxyz\nabc" |> .map solvePart2 == Ok None

test "spec: fghij and fguij are close, with fgij in common" :=
  let a: BoxId := { letters = "fghij" }
  let b: BoxId := { letters = "fguij" }
  a.hammingDistance b == 1 ∧ a.letters.length == b.letters.length ∧ commonLetters a b == "fgij"
test "spec: abcde and axcye differ at two positions" :=
  ({ letters = "abcde" }: BoxId).hammingDistance { letters = "axcye" } == 2
