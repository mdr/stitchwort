--| Advent of Code 2026, day 1: Dusty Shed. The input is a list of container
--| ID numbers, one per line.
--|
--|   $ stitchwort run Aoc.Year2026.Day01.main < inputs/2026/day01.txt
--|
--| The tests are in `Aoc.Year2026.Day01.Tests` (Tests/).

namespace Aoc.Year2026.Day01
import Std (Fail, IO)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Read ${input.length} characters; not solved yet"
