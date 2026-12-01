--| Advent of Code 2026, day 1: Dusty Shed. The input is a list of container
--| ID numbers, one per line.
--|
--|   $ stitchwort run Aoc.Year2026.Day01.main < inputs/2026/day01.txt
--|
--| The tests are in `Aoc.Year2026.Day01.Tests` (Tests/).

namespace Aoc.Year2026.Day01
import Std (Fail, IO, List, Map, Option, Text)

def main(): {IO, Fail} () :=
  let ids := IO.readAll() |> parseIds
  IO.print "Part 1: ${solvePart1 ids}"

--| The number on a container's label, naming the type of thing inside.
type ContainerId = new Nat

def parseIds (input: Text): {Fail} List ContainerId :=
  input.lines.map (line => line.toNat |> .orFail "an ID is a number, not '${line}'" |> ContainerId)

--| The product of the three IDs that occur most often. Ties among those
--| three don't change the product; a tie between the third and the fourth
--| does, since it leaves the three unsettled, so that fails.
def solvePart1 (ids: List ContainerId): {Fail} Nat :=
  let ranked := Map.counts ids |> .toList |> .sortOn (((_, count)) => count) |> .reverse
  match ranked with
    | [(first, _), (second, _), (third, count), ..rest] =>
      if rest.any (((_, other)) => other == count) then Fail.fail "the third and fourth most common IDs tie"
      else first.value * second.value * third.value
    | _ => Fail.fail "there are fewer than three different IDs"
