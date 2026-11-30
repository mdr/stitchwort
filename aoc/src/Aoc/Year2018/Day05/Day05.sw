--| Advent of Code 2018, day 5: Alchemical Reduction. The input is one long
--| polymer, a line of letters; each letter is a unit, its case its polarity.
--|
--|   $ stitchwort run Aoc.Year2018.Day05.main < inputs/2018/day05.txt
--|
--| The tests are in `Aoc.Year2018.Day05.Tests` (Tests/).

namespace Aoc.Year2018.Day05
import Std (Fail, IO)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Read ${input.length} characters; not solved yet"
