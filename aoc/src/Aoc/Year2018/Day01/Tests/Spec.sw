--| Checks of the specification (Spec/Spec.sw) on the puzzle's worked example.
namespace Aoc.Year2018.Day01.Tests
import Aoc.Year2018.Day01.Spec (..)
import Std (Int, List)

test "frequencies of the worked example" :=
  [0, 1, 2, 3, 4, 5, 6].map (frequencyAfter [1, -2, 3, 1]) == [0, 1, -1, 2, 3, 4, 2]
