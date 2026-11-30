--| Day 4 as the puzzle states it. The log's records, put in time order,
--| say when each guard's shift began and when the guard on duty fell
--| asleep and woke up. Part 1 asks for the guard "that has the most minutes
--| asleep" and the minute "that guard spend[s] asleep the most"; part 2 for
--| the guard "most frequently asleep on the same minute". Each answer is the
--| guard's ID times the minute.
--|
--| The proofs (Proofs/) show that `reconstructNaps` gives the naps the log
--| records, and that `solvePart1` and `solvePart2` give none exactly when
--| nobody slept, fail only on a tie, and otherwise give the only answer the
--| strategy allows (`OnlyStrategy1`, `OnlyStrategy2`).

namespace Aoc.Year2018.Day04.Spec
import Aoc.Year2018.Day04 (..)
import Std (List, Nat, Option)

--| The naps a log in time order records, read as the puzzle says: a
--| `falls asleep` record followed at once by a `wakes up` record is one nap,
--| of the guard whose shift began most recently before it (`onDuty`).
--| Records that fit no nap are passed over.
def recordedNaps (onDuty: Option GuardId): (records: List Record) → List Nap
  | [] => []
  | [{ time = _, event = BeginsShift guard }, ..rest] => recordedNaps (Some guard) rest
  | [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }, ..rest] =>
    match onDuty with
      | Some guard => [{ guard, asleep = sleep.minute, awake = wake.minute }, ..recordedNaps onDuty rest]
      | None => recordedNaps onDuty rest
  | [_, ..rest] => recordedNaps onDuty rest

--| How many minutes `guard` spent asleep, over all the naps.
def minutesAsleep (naps: List Nap) (guard: GuardId): Nat :=
  naps.filter (.guard == guard) |> .sumBy (nap => nap.awake - nap.asleep)

--| How many of `guard`'s naps include `minute`: with one nap a night, the
--| number of nights `guard` was asleep at that minute.
def timesAsleep (naps: List Nap) (guard: GuardId) (minute: Nat): Nat :=
  naps.count (nap => nap.guard == guard && nap.asleep ≤ minute && minute < nap.awake)

--| Strategy 1: `answer` is a guard with the most minutes asleep, times a
--| minute that guard was asleep at most often.
def Strategy1 (naps: List Nap) (answer: Nat): Prop :=
  ∃ (guard: GuardId) (minute: Nat) => answer = guard.value * minute
    ∧ (∀ (other: GuardId) => minutesAsleep naps other ≤ minutesAsleep naps guard)
    ∧ (∀ (otherMinute: Nat) => timesAsleep naps guard otherMinute ≤ timesAsleep naps guard minute)
    ∧ timesAsleep naps guard minute > 0

--| Strategy 2: `answer` is a guard times a minute such that no guard was
--| asleep at any minute more often.
def Strategy2 (naps: List Nap) (answer: Nat): Prop :=
  ∃ (guard: GuardId) (minute: Nat) => answer = guard.value * minute
    ∧ (∀ (other: GuardId) (otherMinute: Nat) => timesAsleep naps other otherMinute ≤ timesAsleep naps guard minute)
    ∧ timesAsleep naps guard minute > 0

--| Strategy 1 with no tie: `answer` is the only guard with the most minutes
--| asleep, times the only minute that guard was asleep at most often.
def OnlyStrategy1 (naps: List Nap) (answer: Nat): Prop :=
  ∃ (guard: GuardId) (minute: Nat) => answer = guard.value * minute
    ∧ (∀ (other: GuardId) => other ≠ guard → minutesAsleep naps other < minutesAsleep naps guard)
    ∧ (∀ (otherMinute: Nat) => otherMinute ≠ minute
      → timesAsleep naps guard otherMinute < timesAsleep naps guard minute)
    ∧ timesAsleep naps guard minute > 0

--| Strategy 2 with no tie: `answer` is the only guard and minute pair asleep
--| most often, multiplied.
def OnlyStrategy2 (naps: List Nap) (answer: Nat): Prop :=
  ∃ (guard: GuardId) (minute: Nat) => answer = guard.value * minute
    ∧ (∀ (other: GuardId) (otherMinute: Nat) => (other, otherMinute) ≠ (guard, minute)
      → timesAsleep naps other otherMinute < timesAsleep naps guard minute)
    ∧ timesAsleep naps guard minute > 0

--| Nobody was asleep for a single minute.
def NobodySlept (naps: List Nap): Prop := ∀ (nap: Nap) => nap ∈ naps → nap.awake ≤ nap.asleep

--| A log in time order that keeps the rules: shifts, each a `begins shift`
--| record followed by any number of naps, where a nap is a `falls asleep`
--| record followed at once by a `wakes up` record, both in the midnight
--| hour (as the puzzle promises) and on the same day (as we assume: a nap
--| ends before the shift does). `onDuty` says whether a shift has begun.
def KeepsRules (onDuty: Bool): (records: List Record) → Prop
  | [] => True
  | [{ time = _, event = BeginsShift _ }, ..rest] => KeepsRules True rest
  | [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }, ..rest] =>
    onDuty = True ∧ sleep.hour = 0 ∧ wake.hour = 0 ∧ sleep.sameDay wake = True ∧ KeepsRules onDuty rest
  | _ => False
