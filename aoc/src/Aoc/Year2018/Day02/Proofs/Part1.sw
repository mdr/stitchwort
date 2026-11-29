--| Part 1's test is correct: `hasLetterTimes` says whether some letter
--| occurs exactly the given (nonzero) number of times.

namespace Aoc.Year2018.Day02.Proofs
import Aoc.Year2018.Day02 (..)
import Aoc.Year2018.Day02.Spec (..)
import Std (List, Map)

--| For a nonzero `times`, an ID has a letter `times` times exactly when
--| some letter occurs `times` times. `times ≠ 0` is needed: every absent
--| letter occurs 0 times, but the counts only hold letters that occur.
theorem hasLetterTimesCorrect ∀ (boxId: BoxId) (times: Nat)
    (nonzero: times ≠ 0):
    boxId.hasLetterTimes times = True ↔ HasLetterTimes boxId times :=
  let letters := boxId.letters.toList
  let values := (Map.counts letters).values
  {
    forward = found =>
      (Map.memCountsValues letters times nonzero).forward ((List.memContains values times).forward found),
    backward = some =>
      (List.memContains values times).backward ((Map.memCountsValues letters times nonzero).backward some)
  }
