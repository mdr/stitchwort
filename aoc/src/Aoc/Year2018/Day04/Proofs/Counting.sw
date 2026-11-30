--| How often a minute, or a guard and a minute, turns up among the naps'
--| minutes: the counts both parts take their maximum over.

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Bool, Eq, List, Map, Nat, NonEmptyList, Option)

--| A nap's (guard, minute) pairs include a given pair once if the nap is
--| that guard's and includes that minute, and otherwise not at all.
theorem napPairsCount ∀ (nap: Nap) (guard: GuardId) (minute: Nat):
    (nap.minutes.map (asleepAt => (nap.guard, asleepAt))).count (== (guard, minute))
      = Bool.toNat (nap.guard == guard && nap.asleep ≤ minute && minute < nap.awake) :=
  rewrite List.countMap nap.minutes (== (guard, minute)) (asleepAt => (nap.guard, asleepAt)) then
    match same: nap.guard == guard with
      | True => List.countRangeBetweenEq nap.asleep nap.awake minute
      | False => List.countFalse nap.minutes

--| Each (guard, minute) pair turns up in part 2's list as often as the
--| guard was asleep at that minute.
theorem pairsCount ∀ (naps: List Nap) (guard: GuardId) (minute: Nat):
    [for nap in naps, asleepAt in nap.minutes => (nap.guard, asleepAt)].count (== (guard, minute))
      = timesAsleep naps guard minute :=
  rewrite List.countFlatMap (nap => nap.minutes.map (asleepAt => (nap.guard, asleepAt))) (== (guard, minute)) naps,
      List.sumByCong naps _ _ (nap => napPairsCount nap guard minute),
      <- List.countSumBy naps (nap => nap.guard == guard && nap.asleep ≤ minute && minute < nap.awake)

--| A nap that lasts at least a minute has its guard asleep at its first
--| minute.
theorem sleptAtStart ∀ (naps: List Nap) (nap: Nap)
    (inNaps: nap ∈ naps)
    (slept: nap.asleep < nap.awake):
    0 < timesAsleep naps nap.guard nap.asleep :=
  List.countPositive naps _ nap inNaps arithmetic

--| If nobody slept, nobody was asleep at any minute.
theorem nobodyAsleep ∀ (naps: List Nap)
    (nobody: NobodySlept naps)
    (guard: GuardId) (minute: Nat):
    timesAsleep naps guard minute = 0 :=
  List.countNone naps _ (each inNaps =>
    let short := nobody each inNaps
    arithmetic)

--| A guard's group of naps, or none, is the guard's naps.
theorem groupNaps ∀ (naps: List Nap) (guard: GuardId):
    NonEmptyList.orEmpty (Map.get (Map.groupBy naps .guard) guard) = naps.filter (nap => nap.guard == guard) :=
  rewrite Map.getGroupBy .guard guard naps, NonEmptyList.orEmptyNonEmpty then
    List.filterCongMem naps _ _ (each inNaps => Map.Spec.sameKeyDecide guard each.guard)

--| A minute turns up among some naps' minutes as often as it falls in one of
--| the naps.
theorem napsMinutesCount ∀ (naps: List Nap) (minute: Nat):
    (naps.flatMap .minutes).count (== minute) = naps.count (nap => nap.asleep ≤ minute && minute < nap.awake) :=
  rewrite List.countFlatMap .minutes (== minute) naps,
      List.sumByCong naps _ _ (each => List.countRangeBetweenEq each.asleep each.awake minute),
      <- List.countSumBy naps (nap => nap.asleep ≤ minute && minute < nap.awake)

--| How often a guard was asleep at a minute, counted over their own naps.
theorem timesAsleepOwn ∀ (naps: List Nap) (guard: GuardId) (minute: Nat):
    timesAsleep naps guard minute
      = (naps.filter (nap => nap.guard == guard)).count (nap => nap.asleep ≤ minute && minute < nap.awake) :=
  (List.countFilterAnd naps (.guard == guard) (nap => nap.asleep ≤ minute && minute < nap.awake)).flipped

--| A guard's minutes asleep don't change if naps that last no time are
--| dropped.
theorem minutesAsleepSlept ∀ (naps: List Nap) (guard: GuardId):
    minutesAsleep (naps.filter (.length > 0)) guard = minutesAsleep naps guard :=
  let theirs := (nap: Nap) => if nap.guard == guard then nap.awake - nap.asleep else 0
  calc minutesAsleep (naps.filter (.length > 0)) guard
    _ = (naps.filter (.length > 0)).sumBy theirs := List.sumByFilter _ _ _
    _ = naps.sumBy (nap => if nap.length > 0 then theirs nap else 0) := List.sumByFilter _ _ _
    _ = naps.sumBy theirs := List.sumByCong naps _ _ (nap =>
      match long: nap.length > 0 with
        | True => byComputing
        | False =>
          match mine: nap.guard == guard with
            | True => arithmetic
            | False => byComputing)
    _ = minutesAsleep naps guard := (List.sumByFilter _ _ _).flipped

--| How often a guard was asleep at a minute doesn't change if naps that last
--| no time are dropped.
theorem timesAsleepSlept ∀ (naps: List Nap) (guard: GuardId) (minute: Nat):
    timesAsleep (naps.filter (.length > 0)) guard minute = timesAsleep naps guard minute :=
  List.countFilter naps _ _ (each holds => arithmetic)
