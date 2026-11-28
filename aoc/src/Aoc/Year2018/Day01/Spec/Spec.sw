--| Day 1, part 2 as the puzzle states it: going through the changes over and
--| over from a frequency of 0, the first frequency the device reaches twice.
--| The proofs (Proofs/) show `solvePart2` meets it, and the tests
--| (Tests/Spec.sw) check it on the puzzle's example.

namespace Aoc.Year2018.Day01.Spec
import Std (Int, List, NonEmptyList, Stream)

--| The frequency after the first `n` changes, going through the list over and over.
def frequencyAfter (changes: NonEmptyList Int) (n: Nat): Int := (Stream.cycle changes).take n |> .sum

--| `frequency` is the first frequency reached twice: it is the frequency at
--| two moments, `earlier` and `later`, and no frequency repeats before `later`.
def FirstRepeat (changes: NonEmptyList Int) (frequency: Int): Prop :=
  ∃ (earlier later: Nat) => earlier < later
    ∧ frequencyAfter changes earlier = frequency
    ∧ frequencyAfter changes later = frequency
    ∧ ∀ (i j: Nat) => i < j < later → frequencyAfter changes i ≠ frequencyAfter changes j

--| No frequency is ever reached twice.
def NeverRepeats (changes: NonEmptyList Int): Prop :=
  ∀ (i j: Nat) => i < j → frequencyAfter changes i ≠ frequencyAfter changes j
