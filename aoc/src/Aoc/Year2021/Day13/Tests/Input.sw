--| The real puzzle input (aoc/inputs/2021/day13.txt, committed), through
--| `include`: the answers are checked on it when the tests run.
namespace Aoc.Year2021.Day13.Tests
import Aoc.Year2021.Day13 (..)
import Std (Fail, Text)

def inputPaper: Result Paper Text := Fail.toResult (() => parsePaper (include "../../../../../inputs/2021/day13.txt"))

test "real input, part 1" := solvePart1 inputPaper.orFail == 666

def lettersPicture: Text := """
  .##....##.#..#..##..####.#..#.#..#.#..#
  #..#....#.#..#.#..#....#.#..#.#.#..#..#
  #.......#.####.#..#...#..####.##...#..#
  #.......#.#..#.####..#...#..#.#.#..#..#
  #..#.#..#.#..#.#..#.#....#..#.#.#..#..#
  .##...##..#..#.#..#.####.#..#.#..#..##."""

--| The picture spells CJHAZHKU (Matt's Scala solution's picture, row for
--| row); `readLetters` reads it.
test "real input, part 2" := showPicture (solvePart2 inputPaper.orFail) == lettersPicture
test "real input, part 2's letters" := readLetters (solvePart2 inputPaper.orFail) == "CJHAZHKU"
