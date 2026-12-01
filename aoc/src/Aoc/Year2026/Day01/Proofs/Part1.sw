--| Part 1 is correct: `solvePart1`'s answer is the product of the only
--| three IDs that each occur more often than every other ID
--| (`part1Correct`), and it fails exactly when there are no such three,
--| because there are fewer than three different IDs or the third and
--| fourth most common tie (`part1Fails`).

namespace Aoc.Year2026.Day01.Proofs
import Aoc.Year2026.Day01 (..)
import Aoc.Year2026.Day01.Spec (..)
import Std (Fail, List, Result)

theorem part1Correct ∀ (ids: List ContainerId) (answer: Nat)
    (solved: Fail.toResult (() => solvePart1 ids) = Ok answer):
    MostCommonThree ids answer :=
  (mostCommonIsTop ids answer).backward
    (firstThreeCorrect True ids _
      (ranksOfPerm ids _ (List.sortOnDescendingPerm (idCounts ids) .snd))
      (mostCommonFirst ids)
      answer
      solved)

theorem part1Fails ∀ (ids: List ContainerId):
    (∃ (message: Text) => Fail.toResult (() => solvePart1 ids) = Err message)
      ↔ ¬(∃ (answer: Nat) => MostCommonThree ids answer) :=
  firstThreeFails True ids _ (ranksOfPerm ids _ (List.sortOnDescendingPerm (idCounts ids) .snd)) (mostCommonFirst ids)
