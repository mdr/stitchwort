--| Part 1 is correct: `solvePart1`'s answer is the only one strategy 1
--| allows (`part1Correct`), and it fails exactly when no answer is the only
--| one, because nobody slept or there's a tie (`part1Fails`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Eq, Fail, List, Map, Nat, NonEmptyList, Option, Result)

--| A guard's minutes asleep in all, from their group of naps.
theorem minutesAsleepGroup ∀ (naps: List Nap) (guard: GuardId):
    minutesAsleep naps guard = (NonEmptyList.orEmpty (Map.get (naps.groupBy .guard) guard)).sumBy .length :=
  rewrite groupNaps naps guard then List.sumByCong _ _ _ (nap => (napLength nap).flipped)

--| How often a guard was asleep at a minute, from their group of naps.
theorem timesAsleepGroup ∀ (naps: List Nap) (guard: GuardId) (guardNaps: NonEmptyList Nap)
    (there: Map.get (naps.groupBy .guard) guard = Some guardNaps) (minute: Minute):
    (guardNaps.flatMap .minutes).count (== minute) = timesAsleep naps guard minute :=
  let own := groupNaps naps guard
  rewrite there at own then
    rewrite NonEmptyList.flatMapToList guardNaps Nap.minutes,
        napsMinutesCount guardNaps.toList minute,
        own,
        timesAsleepOwn naps guard minute

--| A nap counts towards its guard's minutes asleep.
theorem napInMinutesAsleep ∀ (naps: List Nap) (nap: Nap)
    (inNaps: nap ∈ naps):
    nap.awake.value - nap.asleep.value ≤ minutesAsleep naps nap.guard :=
  let own := (each: Nap) => each.guard == nap.guard
  List.memLeSumBy
    (each => each.awake.value - each.asleep.value)
    (naps.filter own)
    nap
    (List.memFilterIntro naps own inNaps arithmetic)

--| The group sums `solvePart1` compares are the guards' minutes asleep.
theorem guardScores ∀ (naps: List Nap):
    Scores
      (naps.filter (.length > 0) |> .groupBy .guard)
      (_ guardNaps => guardNaps.sumBy .length)
      (minutesAsleep naps) :=
  let slept := naps.filter (.length > 0)
  Both
    (guard guardNaps there =>
      let total := minutesAsleepGroup slept guard
      rewrite there at total then rewrite <- minutesAsleepSlept naps guard, total)
    (guard missing =>
      let total := minutesAsleepGroup slept guard
      rewrite missing at total then rewrite <- minutesAsleepSlept naps guard, total)

--| The minute tallies `mostAsleepMinute` compares, for a guard's group, are
--| how often that guard was asleep at each minute.
theorem minuteScores ∀ (naps: List Nap) (guard: GuardId) (guardNaps: NonEmptyList Nap)
    (there: Map.get (naps.filter (.length > 0) |> .groupBy .guard) guard = Some guardNaps):
    Scores (Map.counts (guardNaps.flatMap .minutes)) (_ count => count) (timesAsleep naps guard) :=
  let minutes := guardNaps.flatMap .minutes
  let times: ∀ (minute: Minute) => minutes.count (== minute) = timesAsleep naps guard minute := minute =>
    Eq.trans
      (timesAsleepGroup (naps.filter (.length > 0)) guard guardNaps there minute)
      (timesAsleepSlept naps guard minute)
  Both
    (minute count counted => Eq.trans (times minute).flipped (Map.countsGet minutes minute count counted).flipped)
    (minute missing =>
      let counted := Map.getOrCounts minute minutes
      rewrite missing at counted then rewrite <- times minute, counted.flipped)

--| A guard with a group of naps that last some time has a nap that lasts
--| some time.
theorem groupHasNap ∀ (naps: List Nap) (guard: GuardId) (guardNaps: NonEmptyList Nap)
    (there: Map.get (naps.filter (.length > 0) |> .groupBy .guard) guard = Some guardNaps):
    ∃ (nap: Nap) => nap ∈ naps ∧ nap.guard = guard ∧ nap.asleep < nap.awake :=
  let own := groupNaps (naps.filter (.length > 0)) guard
  rewrite there at own then
    let first: guardNaps.head ∈ (naps.filter (.length > 0)).filter (.guard == guard) :=
      rewrite <- own then Inl byComputing
    let (inSlept, mine) := List.memFilter _ _ first
    let (inNaps, long) := List.memFilter naps _ inSlept
    let sameValue := mine.read
    let lasts := napLength guardNaps.head
    (guardNaps.head, inNaps, arithmetic, arithmetic)

--| `solvePart1` picks among its guard groups' entries; their keys are
--| `maxKeysBy`'s winners.
theorem guardKeys ∀ (naps: List Nap) (winners: List (GuardId, NonEmptyList Nap))
    (found: (naps.filter (.length > 0)
      |> .groupBy .guard
      |> .toList
      |> .maxAllBy (((_, guardNaps)) => guardNaps.sumBy .length))
      = winners):
    (naps.filter (.length > 0) |> .groupBy .guard).maxKeysBy (_ guardNaps => guardNaps.sumBy .length)
      = winners.map Pair.fst :=
  Eq.trans (Map.maxKeysByToList _ _) (Eq.cong (.map Pair.fst) found)

--| A winning entry is the guard's group.
theorem guardEntry ∀ (naps: List Nap) (guard: GuardId) (guardNaps: NonEmptyList Nap)
    (won: (guard, guardNaps) ∈ (naps.filter (.length > 0)
      |> .groupBy .guard
      |> .toList
      |> .maxAllBy (((_, guardNaps)) => guardNaps.sumBy .length))):
    Map.get (naps.filter (.length > 0) |> .groupBy .guard) guard = Some guardNaps :=
  let (inList, _) := (List.memMaxAllBy _ _ (guard, guardNaps)).forward won
  (Map.memToList _ guard guardNaps).forward inList

--| A guard that sleeps longer than every other slept some time.
theorem beaterSlept ∀ (naps: List Nap) (best: GuardId)
    (beatsAll: ∀ (other: GuardId) => other ≠ best → minutesAsleep naps other < minutesAsleep naps best):
    0 < minutesAsleep naps best :=
  let differs: GuardId (best.value + 1) ≠ best := same =>
    let values := Eq.cong .value same
    arithmetic
  let beaten := beatsAll (GuardId (best.value + 1)) differs
  arithmetic

--| The answer is the lone sleepiest guard times their lone most-slept
--| minute. Proof idea: `solvePart1` answers only when it finds one guard
--| and then one minute; the group sums and minute tallies it compares are
--| `minutesAsleep` and `timesAsleep` (`guardScores`, `minuteScores`), so
--| each lone winner beats every other (`onlyWinnerBeats`).
theorem part1Correct ∀ (naps: List Nap) (answer: Nat)
    (solved: Fail.toResult (() => solvePart1 naps) = Ok answer):
    Strategy1 naps answer :=
  let byGuard := naps.filter (.length > 0) |> .groupBy .guard
  match sleepiest: byGuard.toList.maxAllBy (((_, guardNaps)) => guardNaps.sumBy .length) with
    | [(guard, guardNaps)] =>
      let keys := guardKeys naps [(guard, guardNaps)] sleepiest
      let there := guardEntry naps guard guardNaps (rewrite sleepiest then Inl byComputing)
      let minuteCounts := Map.counts (guardNaps.flatMap .minutes)
      match mostOften: minuteCounts.maxKeysBy (_ count => count) with
        | [minute] =>
          let times := minuteScores naps guard guardNaps there
          let (count, counted, _) :=
            (Map.memMaxKeysBy minuteCounts (_ count => count) minute).forward (rewrite mostOften then Inl byComputing)
          let positiveTimes: 0 < timesAsleep naps guard minute :=
            rewrite times.left minute count counted then Map.countsPositive _ minute count counted
          let (nap, inNaps, mine, slept) := groupHasNap naps guard guardNaps there
          let lasts := napInMinutesAsleep naps nap inNaps
          let positiveMinutes: 0 < minutesAsleep naps guard := rewrite <- mine then arithmetic
          (
            guard,
            minute,
            (Result.okInjective solved).flipped,
            onlyWinnerBeats byGuard _ _ (guardScores naps) guard keys positiveMinutes,
            onlyWinnerBeats minuteCounts _ _ times minute mostOften positiveTimes,
            positiveTimes
          )

--| `solvePart1` fails exactly when no answer is the only one. Proof idea:
--| if it answers, `part1Correct` gives the only answer. If it fails, either
--| no guard slept, but an only answer's guard slept longer than another
--| (`beaterSlept`, `positiveWins`); or the guards tie, leaving none that
--| beats every other (`tiedNoneBeats`); or one guard is sleepiest, so an
--| only answer's guard is that guard (`beaterIsWinner`), whose minutes
--| either tie or are all empty, which can't be (`groupHasNap`).
theorem part1Fails ∀ (naps: List Nap):
    (∃ (message: Text) => Fail.toResult (() => solvePart1 naps) = Err message)
      ↔ ¬(∃ (answer: Nat) => Strategy1 naps answer) :=
  let byGuard := naps.filter (.length > 0) |> .groupBy .guard
  {
    forward = (message, failed) =>
      (answer, (best, bestMinute, _, beatsGuards, beatsMinutes, _)) =>
        match sleepiest: byGuard.toList.maxAllBy (((_, guardNaps)) => guardNaps.sumBy .length) with
          | [] =>
            let keys := guardKeys naps [] sleepiest
            positiveWins byGuard _ _ (guardScores naps) best (beaterSlept naps best beatsGuards) keys
          | [(guard, guardNaps)] =>
            let keys := guardKeys naps [(guard, guardNaps)] sleepiest
            let there := guardEntry naps guard guardNaps (rewrite sleepiest then Inl byComputing)
            let minuteCounts := Map.counts (guardNaps.flatMap .minutes)
            let times := minuteScores naps guard guardNaps there
            match mostOften: minuteCounts.maxKeysBy (_ count => count) with
              | [] =>
                let (nap, napInNaps, mine, slept) := groupHasNap naps guard guardNaps there
                let atStart := sleptAtStart naps nap napInNaps slept
                positiveWins minuteCounts _ _ times nap.asleep (rewrite <- mine then atStart) mostOften
              | [first, second, ..rest] =>
                let same := beaterIsWinner byGuard _ _ (guardScores naps) guard keys best beatsGuards
                rewrite same at beatsMinutes then
                  tiedNoneBeats minuteCounts _ _ times first second rest mostOften bestMinute beatsMinutes
          | [(first, _), (second, _), ..rest] =>
            let keys := guardKeys naps _ sleepiest
            tiedNoneBeats byGuard _ _ (guardScores naps) first second (rest.map Pair.fst) keys best beatsGuards,
    backward = noAnswer =>
      match result: Fail.toResult (() => solvePart1 naps) with
        | Ok answer => (noAnswer (answer, part1Correct naps answer result)).impossible
        | Err message => (message, result)
  }
