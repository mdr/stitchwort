--| The real puzzle input (aoc/inputs/2024/day08.txt, committed), through
--| `include`: the answers are checked on it when the tests run.
namespace Aoc.Year2024.Day08.Tests
import Aoc.Year2024.Day08 (..)
import Std (Fail, Result, Text)

def inputCity: Result City Text := Fail.toResult (() => parseCity (include "../../../../../inputs/2024/day08.txt"))

test "real input, part 1" := solvePart1 inputCity.orFail == 344
test "real input, part 2" := solvePart2 inputCity.orFail == 1182
test "real input, size" :=
  let city := inputCity.orFail
  city.height == 50 && city.width == 50 && city.antennas.length == 207

--| Every frequency has a second antenna, so every antenna is a part 2
--| antinode.
test "real input, no lone antennas" :=
  let city := inputCity.orFail
  city.antennas.all (antenna => city.antennaPairs.any (.fst == antenna.position))

--| No two antennas of a frequency are a multiple of 3 apart in both
--| directions, so there are no antinodes between antennas: each pair has one
--| on either side, as the puzzle says.
test "real input, no antinodes between antennas" :=
  inputCity.orFail.antennaPairs.all ((far, near) => (near.minus far).rows % 3 != 0 || (near.minus far).columns % 3 != 0)
