--| Advent of Code 2018, day 6: Chronal Coordinates. The input is a list of
--| coordinates, one `x, y` pair per line.
--|
--|   $ stitchwort run Aoc.Year2018.Day06.main < inputs/2018/day06.txt
--|
--| The tests are in `Aoc.Year2018.Day06.Tests` (Tests/).

namespace Aoc.Year2018.Day06
import Std (Fail, IO)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Read ${input.length} characters; not solved yet"
