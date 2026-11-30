--| Part 1 is correct: `solvePart1`'s answer meets strategy 1
--| (`part1Correct`), and it gives none exactly when nobody slept
--| (`part1None`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Eq, List, Map, Nat, NonEmptyList, Option)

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

--| The guard whose group has the most minutes asleep is asleep for at
--| least as long as any other.
theorem sleepiestMost ∀ (naps: List Nap) (guard: GuardId) (guardNaps: NonEmptyList Nap)
    (sleepiest: (naps.groupBy .guard).maxBy (_ guardNaps => guardNaps.sumBy .length) = Some (guard, guardNaps))
    (other: GuardId):
    minutesAsleep naps other ≤ minutesAsleep naps guard :=
  let (there, sleepier) :=
    mapMaxByFacts (naps.groupBy .guard) (_ guardNaps => guardNaps.sumBy .length) guard guardNaps sleepiest
  rewrite minutesAsleepGroup naps other, minutesAsleepGroup naps guard, there then
    match theirs: Map.get (naps.groupBy .guard) other with
      | Some otherNaps => sleepier other otherNaps theirs
      | None => arithmetic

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

--| A group of naps lasting some minutes in all has a minute asleep.
theorem groupMinute ∀ (guardNaps: NonEmptyList Nap)
    (slept: 0 < guardNaps.sumBy .length):
    mostAsleepMinute guardNaps ≠ None :=
  let total := List.lengthFlatMap Nap.minutes guardNaps.toList
  let lengths := List.sumByCong guardNaps.toList _ _ (each => List.lengthRange each.asleep each.awake)
  match minutes: guardNaps.toList.flatMap .minutes with
    | [] => arithmetic
    | [first, ..rest] =>
      let occurs := List.countPositive [first, ..rest] (== first) first (Inl byComputing) arithmetic
      let present := countsPresent [first, ..rest] first occurs
      maxKeyByNone (Map.counts [first, ..rest]) (_ count => count) _ _ present

--| The answer is the sleepiest guard times their most-slept minute. Proof
--| idea: a guard's group of naps is their naps, so the group sums and the
--| minute tallies `maxBy` and `maxKeyBy` compare are `minutesAsleep` and
--| `timesAsleep`; a minute missing from the tally was never slept.
theorem part1Correct ∀ (naps: List Nap) (answer: Nat) (solved: solvePart1 naps = Some answer): Strategy1 naps answer :=
  let groups := naps.groupBy .guard
  match sleepiest: groups.maxBy (_ guardNaps => guardNaps.sumBy .length) with
    | Some (guard, guardNaps) =>
      match minuteFound: mostAsleepMinute guardNaps with
        | Some minute =>
          let (there, sleepier) :=
            mapMaxByFacts groups (_ guardNaps => guardNaps.sumBy .length) guard guardNaps sleepiest
          let mostMinutes := sleepiestMost naps guard guardNaps sleepiest
          let minutes := guardNaps.flatMap .minutes
          let (count, counted, mostOften) := maxKeyByFacts (Map.counts minutes) (_ count => count) minute minuteFound
          let times :=
            Eq.trans (countsGet minutes minute count counted) (timesAsleepGroup naps guard guardNaps there minute)
          let positive := Map.countsPositive minutes minute count counted
          let mostTimes: ∀ (otherMinute: Nat) => timesAsleep naps guard otherMinute ≤ timesAsleep naps guard minute :=
            otherMinute =>
              let otherTimes := timesAsleepGroup naps guard guardNaps there otherMinute
              if occurs: 0 < minutes.count (== otherMinute) then
                let beaten := mostOften otherMinute _ (countsPresent minutes otherMinute occurs)
                arithmetic
              else arithmetic
          (guard, minute, (Option.someInjective solved).flipped, mostMinutes, mostTimes, arithmetic)

--| Part 1 finds a guard whenever anyone has naps, and that guard a minute
--| whenever their naps last any time; the sleepiest guard's naps last as
--| long as any nap.
theorem part1None ∀ (naps: List Nap): solvePart1 naps = None ↔ NobodySlept naps := {
  forward = solved =>
    (each inNaps =>
      if short: each.awake ≤ each.asleep then short
      else
        let lasts := napInMinutesAsleep naps each inNaps
        let own := groupNaps naps each.guard
        let mine := List.memFilterIntro naps (.guard == each.guard) inNaps arithmetic
        match sleepiest: (naps.groupBy .guard).maxBy (_ guardNaps => guardNaps.sumBy .length) with
          | None =>
            match theirs: Map.get (naps.groupBy .guard) each.guard with
              | Some eachNaps =>
                (mapMaxByNone _
                  (_ guardNaps => guardNaps.sumBy .length)
                  each.guard
                  eachNaps
                  theirs
                  sleepiest).impossible
              | None => (rewrite <- own at mine then mine).impossible
          | Some (guard, guardNaps) =>
            match minuteFound: mostAsleepMinute guardNaps with
              | None =>
                let most := sleepiestMost naps guard guardNaps sleepiest each.guard
                let (there, sleepier) :=
                  mapMaxByFacts (naps.groupBy .guard) (_ guardNaps => guardNaps.sumBy .length) guard guardNaps sleepiest
                let total := minutesAsleepGroup naps guard
                rewrite there at total then (groupMinute guardNaps arithmetic minuteFound).impossible),
  backward = nobody =>
    match sleepiest: (naps.groupBy .guard).maxBy (_ guardNaps => guardNaps.sumBy .length) with
      | None => byComputing
      | Some (guard, guardNaps) =>
        match minuteFound: mostAsleepMinute guardNaps with
          | None => byComputing
          | Some minute =>
            let (there, sleepier) :=
              mapMaxByFacts (naps.groupBy .guard) (_ guardNaps => guardNaps.sumBy .length) guard guardNaps sleepiest
            let minutes := guardNaps.flatMap .minutes
            let (count, counted, mostOften) := maxKeyByFacts (Map.counts minutes) (_ count => count) minute minuteFound
            let times :=
              Eq.trans (countsGet minutes minute count counted) (timesAsleepGroup naps guard guardNaps there minute)
            let positive := Map.countsPositive minutes minute count counted
            let none := nobodyAsleep naps nobody guard minute
            arithmetic
}
