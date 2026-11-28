--| Part 1 is correct: `solvePart1` is the frequency after all of the
--| changes, once through.

namespace Aoc.Year2018.Day01.Proofs
import Aoc.Year2018.Day01 (..)
import Aoc.Year2018.Day01.Spec (..)
import Std (NonEmptyList)

theorem part1Correct ∀ (changes: NonEmptyList Int): solvePart1 changes = frequencyAfter changes changes.length :=
  sumIsFrequency changes
