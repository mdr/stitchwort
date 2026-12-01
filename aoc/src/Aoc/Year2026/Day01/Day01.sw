--| Advent of Code 2026, day 1: Dusty Shed. The input is a list of container
--| ID numbers, one per line.
--|
--|   $ stitchwort run Aoc.Year2026.Day01.main < inputs/2026/day01.txt
--|
--| The tests are in `Aoc.Year2026.Day01.Tests` (Tests/).

namespace Aoc.Year2026.Day01
import Std (Fail, IO, List, Map, NonEmptyList, Option, Text)

def main(): {IO, Fail} () :=
  let ids := IO.readAll() |> parseIds
  IO.print "Part 1: ${solvePart1 ids}"
  IO.print "Part 2: ${solvePart2 ids}"

--| The number on a container's label, naming the type of thing inside.
type ContainerId = new Nat

def parseIds (input: Text): {Fail} List ContainerId :=
  input.lines.map (line => line.toNat |> .orFail "an ID is a number, not '${line}'" |> ContainerId)

--| The product of the three IDs that occur most often.
def solvePart1 (ids: List ContainerId): {Fail} Nat := rankByCount ids |> .reverse |> productOfFirstThree

--| The product of the three IDs that occur least often.
def solvePart2 (ids: List ContainerId): {Fail} Nat := rankByCount ids |> productOfFirstThree

--| Each different ID with how often it occurs, least often first.
def rankByCount (ids: List ContainerId): List (ContainerId, Nat) := Map.counts ids |> .toList |> .sortOn .snd

--| The product of the first three IDs of a ranking. Ties among those three
--| don't change the product; a tie between the third and the fourth does,
--| since it leaves the three unsettled, so that fails.
def productOfFirstThree (ranked: List (ContainerId, Nat)): {Fail} Nat := match ranked with
  | [(first, _), (second, _), (third, count), ..rest] =>
    if rest.any (((_, other)) => other == count) then Fail.fail "the third and fourth IDs in the ranking tie"
    else first.value * second.value * third.value
  | _ => Fail.fail "there are fewer than three different IDs"

-- Comparison: grouping IDs by count.

--| The IDs that occur each number of times, fewest occurrences first.
def groupsByCount (ids: List ContainerId): List (List ContainerId) :=
  Map.counts ids |> invert |> .values |> .map .toList

--| Each value of the map, with the keys that have it: a stand-in for a
--| `Map.invert` in std, which a program can't add to.
def invert [auto ord: Ord v] (m: Map k v [ord := o]): Map v (NonEmptyList k) := Map.groupMap m.toList .snd .fst

--| The product of the three IDs that occur most often, by groups.
def solvePart1ByGroups (ids: List ContainerId): {Fail} Nat := groupsByCount ids |> .reverse |> takeThree

--| The product of the three IDs that occur least often, by groups.
def solvePart2ByGroups (ids: List ContainerId): {Fail} Nat := groupsByCount ids |> takeThree

--| Takes whole groups, in order, until there are three IDs. A group that
--| would take the total past three is a tie across the boundary, so that fails.
def takeThree (groups: List (List ContainerId)): {Fail} Nat :=
  --| The three, given how many of them are still to find.
  def fill: (groups: List (List ContainerId)) → (stillToFind: Nat) → {Fail} List ContainerId
    | [], _ => Fail.fail "there are fewer than three different IDs"
    | [group, ..rest], stillToFind =>
      if group.length < stillToFind then group ++ fill rest (stillToFind - group.length)
      else if group.length == stillToFind then group
      else Fail.fail "the third and fourth IDs in the ranking tie"
  fill groups 3 |> .map .value |> .product
