--| Part 2 is correct: `solvePart2`'s answer is the only one strategy 2
--| allows (`part2Correct`), and it fails exactly when no answer is the only
--| one, because nobody slept or there's a tie (`part2Fails`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Eq, Fail, List, Map, Nat, Option, Result)

--| The tallies `solvePart2` compares are how often each guard was asleep at
--| each minute.
theorem pairScores ∀ (naps: List Nap):
    Scores (Map.counts [for nap in naps, minute in nap.minutes => (nap.guard, minute)]) (_ count => count) (((guard,
      minute)) =>
      timesAsleep naps guard minute) :=
  let pairs := [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
  Both
    ((guard, minute) count counted =>
      Eq.trans (pairsCount naps guard minute).flipped (Map.countsGet pairs (guard, minute) count counted).flipped)
    ((guard, minute) missing =>
      let counted := Map.getOrCounts (guard, minute) pairs
      rewrite missing at counted then rewrite <- pairsCount naps guard minute, counted.flipped)

--| The answer is the lone guard and minute pair asleep most often: the
--| tally's lone winner beats every other pair (`onlyWinnerBeats`).
theorem part2Correct ∀ (naps: List Nap) (answer: Nat)
    (solved: Fail.toResult (() => solvePart2 naps) = Ok answer):
    OnlyStrategy2 naps answer :=
  let tally := Map.counts [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
  let scores := pairScores naps
  match mostOften: tally.maxKeysBy (_ count => count) with
    | [(guard, minute)] =>
      let (count, counted, _) :=
        (Map.memMaxKeysBy tally (_ count => count) (guard, minute)).forward (rewrite mostOften then Inl byComputing)
      let positive: 0 < timesAsleep naps guard minute :=
        rewrite scores.left (guard, minute) count counted then Map.countsPositive _ (guard, minute) count counted
      (
        guard,
        minute,
        (Result.okInjective solved).flipped,
        (other otherMinute differs =>
          onlyWinnerBeats tally _ _ scores (guard, minute) mostOften positive (other, otherMinute) differs),
        positive
      )

--| `solvePart2` fails exactly when no answer is the only one: with no
--| winner, an only answer's pair would have been tallied (`positiveWins`);
--| with a tie, no pair beats every other (`tiedNoneBeats`); and an answer
--| is the only one (`part2Correct`).
theorem part2Fails ∀ (naps: List Nap):
    (∃ (message: Text) => Fail.toResult (() => solvePart2 naps) = Err message)
      ↔ ¬(∃ (answer: Nat) => OnlyStrategy2 naps answer) :=
  let tally := Map.counts [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
  let scores := pairScores naps
  {
    forward = (message, failed) =>
      (answer, (best, bestMinute, _, beatsAll, positive)) =>
        match mostOften: tally.maxKeysBy (_ count => count) with
          | [] => positiveWins tally _ _ scores (best, bestMinute) positive mostOften
          | [first, second, ..rest] =>
            tiedNoneBeats tally _ _ scores first second rest mostOften (best, bestMinute) ((other,
              otherMinute) differs =>
              beatsAll other otherMinute differs),
    backward = noAnswer =>
      match result: Fail.toResult (() => solvePart2 naps) with
        | Ok answer => (noAnswer (answer, part2Correct naps answer result)).impossible
        | Err message => (message, result)
  }
