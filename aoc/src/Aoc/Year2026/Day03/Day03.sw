--| Advent of Code 2026, day 3: Foggy Forest. The input is a map of the
--| trees, one row per line: `#` a tree, `.` ground.
--|
--|   $ stitchwort run Aoc.Year2026.Day03.main < inputs/2026/day03.txt
--|
--| The tests are in `Aoc.Year2026.Day03.Tests` (Tests/).

namespace Aoc.Year2026.Day03
import Std (Fail, IO)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Read ${input.length} characters; not solved yet"
