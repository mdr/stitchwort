--| Part 2 is correct: `solvePart2`'s answer is the only one strategy 2
--| allows (`part2Correct`), and it fails exactly when no answer is the only
--| one, because nobody slept or there's a tie (`part2Fails`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Bag, Eq, Fail, List, Map, Nat, Option, Result)

--| The tallies `solvePart2` compares are how often each guard was asleep at
--| each minute.
theorem pairCounted ∀ (naps: List Nap):
    Counted [for nap in naps, minute in nap.minutes => (nap.guard, minute)].toBag (((guard, minute)) =>
      timesAsleep naps guard minute) :=
  ((guard, minute)) =>
    Eq.trans
      (Bag.countFromList [for nap in naps, minute in nap.minutes => (nap.guard, minute)] (guard, minute))
      (pairsCount naps guard minute)

--| The answer is the lone guard and minute pair asleep most often: the
--| tally's lone winner beats every other pair (`countedOnlyBeats`).
theorem part2Correct ∀ (naps: List Nap) (answer: Nat)
    (solved: Fail.toResult (() => solvePart2 naps) = Ok answer):
    Strategy2 naps answer :=
  let tally := [for nap in naps, minute in nap.minutes => (nap.guard, minute)].toBag
  let scores := pairCounted naps
  match mostOften: tally.mostCommonAll with
    | [(guard, minute)] =>
      let (present, _) := (Bag.memMostCommonAll tally (guard, minute)).forward (rewrite mostOften then Inl byComputing)
      let positive: 0 < timesAsleep naps guard minute := rewrite <- scores (guard, minute) then present
      (
        guard,
        minute,
        (Result.okInjective solved).flipped,
        (other otherMinute differs =>
          countedOnlyBeats scores (guard, minute) mostOften positive (other, otherMinute) differs),
        positive
      )

--| `solvePart2` fails exactly when no answer is the only one: with no
--| winner, an only answer's pair would have been tallied (`countedPositiveWins`);
--| with a tie, no pair beats every other (`countedTiedNoneBeats`); and an answer
--| is the only one (`part2Correct`).
theorem part2Fails ∀ (naps: List Nap):
    (∃ (message: Text) => Fail.toResult (() => solvePart2 naps) = Err message)
      ↔ ¬(∃ (answer: Nat) => Strategy2 naps answer) :=
  let tally := [for nap in naps, minute in nap.minutes => (nap.guard, minute)].toBag
  let scores := pairCounted naps
  {
    forward = (message, failed) =>
      (answer, (best, bestMinute, _, beatsAll, positive)) =>
        match mostOften: tally.mostCommonAll with
          | [] => countedPositiveWins scores (best, bestMinute) positive mostOften
          | [first, second, ..rest] => countedTiedNoneBeats scores mostOften (best, bestMinute) ((other,
            otherMinute) differs =>
            beatsAll other otherMinute differs),
    backward = noAnswer =>
      match result: Fail.toResult (() => solvePart2 naps) with
        | Ok answer => (noAnswer (answer, part2Correct naps answer result)).impossible
        | Err message => (message, result)
  }
