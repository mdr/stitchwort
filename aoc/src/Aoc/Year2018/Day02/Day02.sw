--| Advent of Code 2018, day 2: Inventory Management System. Each line is a
--| box ID. Part 1 is a checksum: the number of IDs with some letter exactly
--| twice, times the number with some letter exactly three times.
--|
--|   $ stitchwort run Aoc.Year2018.Day02.main < inputs/2018/day02.txt
--|
--| The tests are in `Aoc.Year2018.Day02.Tests` (Tests/).

namespace Aoc.Year2018.Day02
import Std (Bag, Char, Fail, IO, List, Map, NonEmptyList, Option, Parse, Text)

def main(): {IO, Fail} () :=
  let boxIds := parseBoxIds IO.readAll()
  IO.print "Part 1: ${solvePart1 boxIds}"
  IO.print "Part 2: ${solvePart2 boxIds |> .orFail "no two box IDs differ at exactly one position"}"

--| The puzzle input: one box ID per line, such as `abcdef`.
def parseBoxIds (input: Text): {Fail} List BoxId :=
  Parse.eachLine input (() => { letters = Parse.takeWhile1 "a lowercase letter" Char.isAsciiLowercase })

--| The checksum: how many IDs have some letter exactly twice, times how many
--| have some letter exactly three times. An ID with two letters twice still
--| counts once.
def solvePart1 (boxIds: List BoxId): Nat := boxIds.count (.hasLetterTimes 2) * boxIds.count (.hasLetterTimes 3)

--| A box's ID: lowercase letters, such as `bababc`.
type BoxId = { letters: Text }

--| Whether some letter occurs exactly `times` times in the ID.
def BoxId.hasLetterTimes (boxId: BoxId) (times: Nat): Bool :=
  times ∈ (boxId.letters.toList |> .toBag |> .counts |> .values)

--| The letters the two boxes of prototype fabric have in common: theirs are
--| the IDs that differ at exactly one position. Each ID is filed under each of
--| its templates, and a template filed under two different IDs is the answer.
--| Duplicate IDs are dropped first, since two copies of one ID share every
--| template. `None` if no two IDs differ at exactly one position.
def solvePart2 (boxIds: List BoxId): Option Text :=
  boxIds.unique |> groupByMulti .templates |> .findKey (_ ids => ids.length > 1) |> .map .commonLetters

--| An ID with one position blanked out (`None`), such as `fg_ij`.
type Template = { slots: List (Option Char) }

--| The ID's templates, one for each position, in order.
def BoxId.templates (boxId: BoxId): List Template := 0 ..< boxId.letters.length |> .map boxId.templateWithBlankAt

--| The ID with the letter at `position` blanked out: `fghij` at 2 is `fg_ij`.
def BoxId.templateWithBlankAt (boxId: BoxId) (position: Nat): Template :=
  { slots = boxId.letters.toList.map Some |> .set position None }

--| The letters left once the blank is removed.
def Template.commonLetters (template: Template): Text := template.slots.somes |> Text.fromList

--| A multimap: each element under every one of its keys, each group in list
--| order and never empty.
def groupByMulti [auto ord: Ord k] (xs: List a) (keys: a → List k): Map k (NonEmptyList a) :=
  [for x in xs, key in keys x => (key, NonEmptyList.singleton x)]
    |> Map.fromListWith (later earlier => earlier.append later)
