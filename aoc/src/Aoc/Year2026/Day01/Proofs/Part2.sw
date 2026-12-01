--| Part 2 is correct: `solvePart2`'s answer is the product of the only
--| three IDs that each occur less often than every other ID
--| (`part2Correct`), and it fails exactly when there are no such three,
--| because there are fewer than three different IDs or the third and
--| fourth least common tie (`part2Fails`).

namespace Aoc.Year2026.Day01.Proofs
import Aoc.Year2026.Day01 (..)
import Aoc.Year2026.Day01.Spec (..)
import Std (Fail, List, Result)

theorem part2Correct ∀ (ids: List ContainerId) (answer: Nat)
    (solved: Fail.toResult (() => solvePart2 ids) = Ok answer):
    LeastCommonThree ids answer :=
  (leastCommonIsTop ids answer).backward
    (firstThreeCorrect False ids _
      (ranksOfPerm ids _ (List.sortOnPerm (idCounts ids) .snd))
      (leastCommonFirst ids)
      answer
      solved)

theorem part2Fails ∀ (ids: List ContainerId):
    (∃ (message: Text) => Fail.toResult (() => solvePart2 ids) = Err message)
      ↔ ¬(∃ (answer: Nat) => LeastCommonThree ids answer) :=
  firstThreeFails False ids _ (ranksOfPerm ids _ (List.sortOnPerm (idCounts ids) .snd)) (leastCommonFirst ids)
