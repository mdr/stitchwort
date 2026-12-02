--| Part 2 is correct: `solvePart2`'s answer is the only one strategy 2
--| allows (`part2Correct`), and it fails exactly when no answer is the only
--| one, because nobody slept or there's a tie (`part2Fails`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Bag, Eq, Fail, List, Map, Nat, Option, Result)

--| The tallies `solvePart2` compares are how often each guard was asleep at
--| each minute.
theorem pairScores ∀ (naps: List Nap):
    Scores ([for nap in naps, minute in nap.minutes => (nap.guard, minute)].toBag.counts) (_ count => count) (((guard,
      minute)) =>
      timesAsleep naps guard minute) :=
  let pairs := [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
  (
    ((guard, minute) count counted =>
      Eq.trans
        (pairsCount naps guard minute).flipped
        (Eq.trans
          (Bag.countSome pairs.toBag (guard, minute) count counted).flipped
          (Bag.countFromList pairs (guard, minute))).flipped),
    ((guard, minute) missing =>
      let counted := Bag.countFromList pairs (guard, minute)
      rewrite missing at counted then rewrite <- pairsCount naps guard minute, counted.flipped)
  )

--| The answer is the lone guard and minute pair asleep most often: the
--| tally's lone winner beats every other pair (`onlyWinnerBeats`).
theorem part2Correct ∀ (naps: List Nap) (answer: Nat)
    (solved: Fail.toResult (() => solvePart2 naps) = Ok answer):
    Strategy2 naps answer :=
  let tally := [for nap in naps, minute in nap.minutes => (nap.guard, minute)].toBag.counts
  let scores := pairScores naps
  match mostOften: tally.maxKeysBy (_ count => count) with
    | [(guard, minute)] =>
      let (count, counted, _) :=
        (Map.memMaxKeysBy tally (_ count => count) (guard, minute)).forward (rewrite mostOften then Inl byComputing)
      let positive: 0 < timesAsleep naps guard minute :=
        rewrite scores.left (guard, minute) count counted then
          (([for nap in naps, minute in nap.minutes => (nap.guard, minute)]).toBag.positive
            (guard, minute)
            count
            counted)
      (
        guard,
        minute,
        (Result.okInjective solved).flipped,
        (other otherMinute differs =>
          onlyWinnerBeats scores (guard, minute) mostOften positive (other, otherMinute) differs),
        positive
      )

--| `solvePart2` fails exactly when no answer is the only one: with no
--| winner, an only answer's pair would have been tallied (`positiveWins`);
--| with a tie, no pair beats every other (`tiedNoneBeats`); and an answer
--| is the only one (`part2Correct`).
theorem part2Fails ∀ (naps: List Nap):
    (∃ (message: Text) => Fail.toResult (() => solvePart2 naps) = Err message)
      ↔ ¬(∃ (answer: Nat) => Strategy2 naps answer) :=
  let tally := [for nap in naps, minute in nap.minutes => (nap.guard, minute)].toBag.counts
  let scores := pairScores naps
  {
    forward = (message, failed) =>
      (answer, (best, bestMinute, _, beatsAll, positive)) =>
        match mostOften: tally.maxKeysBy (_ count => count) with
          | [] => positiveWins scores (best, bestMinute) positive mostOften
          | [first, second, ..rest] => tiedNoneBeats scores mostOften (best, bestMinute) ((other,
            otherMinute) differs =>
            beatsAll other otherMinute differs),
    backward = noAnswer =>
      match result: Fail.toResult (() => solvePart2 naps) with
        | Ok answer => (noAnswer (answer, part2Correct naps answer result)).impossible
        | Err message => (message, result)
  }
