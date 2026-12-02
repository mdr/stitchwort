--| Part 1's test is correct: `hasLetterTimes` says whether some letter
--| occurs exactly the given (nonzero) number of times.

namespace Aoc.Year2018.Day02.Proofs
import Aoc.Year2018.Day02 (..)
import Aoc.Year2018.Day02.Spec (..)
import Std (Bag, List)

--| For a nonzero `times`, an ID has a letter `times` times exactly when
--| some letter occurs `times` times. `times ≠ 0` is needed: every absent
--| letter occurs 0 times, but the bag's entries only hold letters that occur.
theorem hasLetterTimesCorrect ∀ (boxId: BoxId) (times: Nat)
    (nonzero: times ≠ 0):
    boxId.hasLetterTimes times ↔ HasLetterTimes boxId times :=
  let letters := boxId.letters.toList
  {
    forward = found =>
      let ((letter, count), listed, isTimes) := List.memMapElim .snd times letters.toBag.entries found.read
      let (_, counted) := (Bag.memEntries letters.toBag letter count).forward listed
      (letter, rewrite <- Bag.countFromList letters letter, counted then isTimes),
    backward = (letter, occurs) =>
      let counted: letters.toBag.count letter = times := rewrite Bag.countFromList letters letter then occurs
      let listed := (Bag.memEntries letters.toBag letter times).backward (arithmetic [nonzero], counted)
      List.memMap letters.toBag.entries (letter, times) listed .snd
  }
