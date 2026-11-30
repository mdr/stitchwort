--| Part 1 is correct: `solvePart1`'s answer is the only one strategy 1
--| allows (`part1Correct`), it gives none exactly when nobody slept
--| (`part1None`), and it fails only on a tie, when no answer is the only
--| one (`part1Tie`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Eq, Fail, List, Map, Nat, NonEmptyList, Option, Result)

--| A guard's minutes asleep in all, from their group of naps.
theorem minutesAsleepGroup ∀ (naps: List Nap) (guard: GuardId):
    minutesAsleep naps guard = (NonEmptyList.orEmpty (Map.get (naps.groupBy .guard) guard)).sumBy .length :=
  rewrite groupNaps naps guard

--| How often a guard was asleep at a minute, from their group of naps.
theorem timesAsleepGroup ∀ (naps: List Nap) (guard: GuardId) (guardNaps: NonEmptyList Nap)
    (there: Map.get (naps.groupBy .guard) guard = Some guardNaps) (minute: Nat):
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
    nap.awake - nap.asleep ≤ minutesAsleep naps nap.guard :=
  let own := (each: Nap) => each.guard == nap.guard
  List.memLeSumBy
    (each => each.awake - each.asleep)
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
  let times: ∀ (minute: Nat) => minutes.count (== minute) = timesAsleep naps guard minute := minute =>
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
    let first: guardNaps.head ∈ guardNaps.toList := Inl byComputing
    let (inSlept, mine) := List.memFilter _ _ (rewrite own at first then first)
    let (inNaps, long) := List.memFilter naps _ inSlept
    (guardNaps.head, inNaps, mine.read, arithmetic)

--| The answer is the lone sleepiest guard times their lone most-slept
--| minute. Proof idea: `solvePart1` answers only when `maxKeysBy` finds one
--| guard and then one minute; the group sums and minute tallies it compares
--| are `minutesAsleep` and `timesAsleep` (`guardScores`, `minuteScores`),
--| so each lone winner beats every other (`onlyWinnerBeats`).
theorem part1Correct ∀ (naps: List Nap) (answer: Nat)
    (solved: Fail.toResult (() => solvePart1 naps) = Ok (Some answer)):
    OnlyStrategy1 naps answer :=
  let byGuard := naps.filter (.length > 0) |> .groupBy .guard
  match sleepiest: byGuard.maxKeysBy (_ guardNaps => guardNaps.sumBy .length) with
    | [] => (Option.noneNotSome answer (Result.okInjective solved)).impossible
    | [guard] =>
      let (guardNaps, there, _) :=
        (Map.memMaxKeysBy byGuard (_ guardNaps => guardNaps.sumBy .length) guard).forward
          (rewrite sleepiest then Inl byComputing)
      rewrite there at solved then
        let minuteCounts := Map.counts (guardNaps.flatMap .minutes)
        match mostOften: minuteCounts.maxKeysBy (_ count => count) with
          | [] => (Option.noneNotSome answer (Result.okInjective solved)).impossible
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
              (Option.someInjective (Result.okInjective solved)).flipped,
              onlyWinnerBeats byGuard _ _ (guardScores naps) guard sleepiest positiveMinutes,
              onlyWinnerBeats minuteCounts _ _ times minute mostOften positiveTimes,
              positiveTimes
            )

--| `solvePart1` gives none just when there are no guards to compare: a nap
--| lasting some time puts its guard among them, and that guard's group
--| has a minute to tally.
theorem part1None ∀ (naps: List Nap): Fail.toResult (() => solvePart1 naps) = Ok None ↔ NobodySlept naps :=
  let byGuard := naps.filter (.length > 0) |> .groupBy .guard
  {
    forward = solved =>
      (each inNaps =>
        if short: each.awake ≤ each.asleep then short
        else
          let lasts := napInMinutesAsleep naps each inNaps
          match sleepiest: byGuard.maxKeysBy (_ guardNaps => guardNaps.sumBy .length) with
            | [] => (positiveWins byGuard _ _ (guardScores naps) each.guard arithmetic sleepiest).impossible
            | [guard] =>
              let (guardNaps, there, _) :=
                (Map.memMaxKeysBy byGuard (_ guardNaps => guardNaps.sumBy .length) guard).forward
                  (rewrite sleepiest then Inl byComputing)
              rewrite there at solved then
                let minuteCounts := Map.counts (guardNaps.flatMap .minutes)
                match mostOften: minuteCounts.maxKeysBy (_ count => count) with
                  | [] =>
                    let (nap, napInNaps, mine, slept) := groupHasNap naps guard guardNaps there
                    let atStart := sleptAtStart naps nap napInNaps slept
                    let times := minuteScores naps guard guardNaps there
                    (positiveWins minuteCounts _ _ times nap.asleep (rewrite <- mine then atStart) mostOften).impossible
                  | [minute] => (Option.someNotNone _ (Result.okInjective solved)).impossible),
    backward = nobody =>
      match sleepiest: byGuard.maxKeysBy (_ guardNaps => guardNaps.sumBy .length) with
        | [] => byComputing
        | [guard, ..rest] =>
          let (guardNaps, there, _) :=
            (Map.memMaxKeysBy byGuard (_ guardNaps => guardNaps.sumBy .length) guard).forward
              (rewrite sleepiest then Inl byComputing)
          let (nap, inNaps, _, slept) := groupHasNap naps guard guardNaps there
          let short := nobody nap inNaps
          let impossible: Void := arithmetic
          impossible.impossible
  }

--| `solvePart1` fails only on a tie, and then no answer is the only one.
--| Proof idea: a tie between guards leaves no guard beating every other
--| (`tiedNoneBeats`); with one sleepiest guard, an only answer's guard must
--| be that guard (`beaterIsWinner`), and a tie between its minutes leaves
--| no minute beating every other.
theorem part1Tie ∀ (naps: List Nap) (message: Text)
    (failed: Fail.toResult (() => solvePart1 naps) = Err message):
    ¬(∃ (answer: Nat) => OnlyStrategy1 naps answer) :=
  (answer, (best, bestMinute, _, beatsGuards, beatsMinutes, _)) =>
    let byGuard := naps.filter (.length > 0) |> .groupBy .guard
    match sleepiest: byGuard.maxKeysBy (_ guardNaps => guardNaps.sumBy .length) with
      | [guard] =>
        let (guardNaps, there, _) :=
          (Map.memMaxKeysBy byGuard (_ guardNaps => guardNaps.sumBy .length) guard).forward
            (rewrite sleepiest then Inl byComputing)
        rewrite there at failed then
          let minuteCounts := Map.counts (guardNaps.flatMap .minutes)
          match mostOften: minuteCounts.maxKeysBy (_ count => count) with
            | [first, second, ..rest] =>
              let same := beaterIsWinner byGuard _ _ (guardScores naps) guard sleepiest best beatsGuards
              rewrite same at beatsMinutes then
                tiedNoneBeats minuteCounts _ _
                  (minuteScores naps guard guardNaps there)
                  first
                  second
                  rest
                  mostOften
                  bestMinute
                  beatsMinutes
      | [first, second, ..rest] =>
        tiedNoneBeats byGuard _ _ (guardScores naps) first second rest sleepiest best beatsGuards
