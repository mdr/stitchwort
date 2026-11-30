--| Part 2 is correct: `solvePart2`'s answer is the only one strategy 2
--| allows (`part2Correct`), it gives none exactly when nobody slept
--| (`part2None`), and it fails only on a tie, when no answer is the only
--| one (`part2Tie`).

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
    (solved: Fail.toResult (() => solvePart2 naps) = Ok (Some answer)):
    OnlyStrategy2 naps answer :=
  let tally := Map.counts [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
  let scores := pairScores naps
  match mostOften: tally.maxKeysBy (_ count => count) with
    | [] => (Option.noneNotSome answer (Result.okInjective solved)).impossible
    | [(guard, minute)] =>
      let (count, counted, _) :=
        (Map.memMaxKeysBy tally (_ count => count) (guard, minute)).forward (rewrite mostOften then Inl byComputing)
      let positive: 0 < timesAsleep naps guard minute :=
        rewrite scores.left (guard, minute) count counted then Map.countsPositive _ (guard, minute) count counted
      (
        guard,
        minute,
        (Option.someInjective (Result.okInjective solved)).flipped,
        (other otherMinute differs =>
          onlyWinnerBeats tally _ _ scores (guard, minute) mostOften positive (other, otherMinute) differs),
        positive
      )

--| `solvePart2`'s tally has a winner just when some nap lasts a minute.
theorem part2None ∀ (naps: List Nap): Fail.toResult (() => solvePart2 naps) = Ok None ↔ NobodySlept naps :=
  let tally := Map.counts [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
  let scores := pairScores naps
  {
    forward = solved =>
      (each inNaps =>
        if short: each.awake ≤ each.asleep then short
        else
          let slept := sleptAtStart naps each inNaps arithmetic
          match mostOften: tally.maxKeysBy (_ count => count) with
            | [] => (positiveWins tally _ _ scores (each.guard, each.asleep) slept mostOften).impossible
            | [(guard, minute)] => (Option.someNotNone _ (Result.okInjective solved)).impossible),
    backward = nobody =>
      match mostOften: tally.maxKeysBy (_ count => count) with
        | [] => byComputing
        | [(guard, minute), ..rest] =>
          let (count, counted, _) :=
            (Map.memMaxKeysBy tally (_ count => count) (guard, minute)).forward (rewrite mostOften then Inl byComputing)
          let positive := Map.countsPositive _ (guard, minute) count counted
          let none := nobodyAsleep naps nobody guard minute
          let same := scores.left (guard, minute) count counted
          let impossible: Void := arithmetic
          impossible.impossible
  }

--| `solvePart2` fails only on a tie, and then no pair beats every other
--| (`tiedNoneBeats`), so no answer is the only one.
theorem part2Tie ∀ (naps: List Nap) (message: Text)
    (failed: Fail.toResult (() => solvePart2 naps) = Err message):
    ¬(∃ (answer: Nat) => OnlyStrategy2 naps answer) :=
  (answer, (best, bestMinute, _, beatsAll, _)) =>
    let tally := Map.counts [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
    match mostOften: tally.maxKeysBy (_ count => count) with
      | [first, second, ..rest] =>
        tiedNoneBeats tally _ _ (pairScores naps) first second rest mostOften (best, bestMinute) ((other,
          otherMinute) differs =>
          beatsAll other otherMinute differs)
