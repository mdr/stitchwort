--| The naps `reconstructNaps` gives are the ones the log records
--| (`reconstructNapsRecorded`), and the order the records come in doesn't
--| change them (`reconstructNapsPerm`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Fail, List, Option, Parse, Result)

--| The records can come in any order: shuffled, they give the same naps,
--| or fail the same way.
theorem reconstructNapsPerm ∀ (records other: List Record)
    (same: List.Perm records other):
    Fail.toResult (() => reconstructNaps records) = Fail.toResult (() => reconstructNaps other) :=
  let sorted: records.sort = other.sort := List.sortEqOfPerm records other same
  rewrite sorted then
    match parsed: Parse.whole other.sort (() => Parse.many shift) with
      | Ok shifts => byComputing
      | Err failure => rewrite sorted

--| What `nap guard` reads: a `falls asleep` record, then a `wakes up`, and
--| the nap between them.
def NapRead (guard: GuardId) (read: List Record) (nap: Nap): Prop :=
  ∃ (sleep wake: Timestamp) => read = [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }]
    ∧ nap = { guard, asleep = sleep.minute, awake = wake.minute }

--| What `shift` reads: a `begins shift` record, then that guard's naps.
def ShiftRead (read: List Record) (naps: List Nap): Prop :=
  ∃ (time: Timestamp) (guard: GuardId) (napsRead: List Record) => read
    = [{ time, event = BeginsShift guard }, ..napsRead]
    ∧ Parse.Each (NapRead guard) napsRead naps

theorem fellAsleepSome ∀ (record: Record) (time: Timestamp)
    (h: record.fellAsleep = Some time):
    record = { time, event = FallsAsleep } :=
  match record with | { time = at, event = FallsAsleep } => rewrite Option.someInjective h

theorem wokeUpSome ∀ (record: Record) (time: Timestamp)
    (h: record.wokeUp = Some time):
    record = { time, event = WakesUp } :=
  match record with | { time = at, event = WakesUp } => rewrite Option.someInjective h

theorem shiftGuardSome ∀ (record: Record) (guard: GuardId)
    (h: record.event.shiftGuard = Some guard):
    record = { time = record.time, event = BeginsShift guard } :=
  match record with | { time = at, event = BeginsShift began } => rewrite Option.someInjective h

theorem readsNap ∀ (guard: GuardId): Parse.Reads (() => nap guard) (NapRead guard) :=
  Parse.readsThen (Parse.readsOne "a guard falling asleep" .fellAsleep) (sleepRead sleep (fellItem, sleepIs, fell) =>
    Parse.readsThen (Parse.readsOne "a guard waking up" .wokeUp) (wakeRead wake (wokeItem, wakeIs, woke) =>
      Parse.readsIf _ _ _ _
        (Parse.readsFail _ _)
        (Parse.readsIf _ _ _ _
          (Parse.readsFail _ _)
          (Parse.readsDone _ (
            sleep,
            wake,
            (rewrite sleepIs, wakeIs, fellAsleepSome fellItem sleep fell, wokeUpSome wokeItem wake woke),
            byComputing
          )))))

theorem readsShift: Parse.Reads shift ShiftRead :=
  Parse.readsThen (Parse.readsOne "a shift beginning" .event.shiftGuard) (beganRead guard (item, readIs, began) =>
    Parse.readsWeaken (Parse.readsMany (() => nap guard) (NapRead guard) (readsNap guard)) (napsRead naps each =>
      let itemIs := shiftGuardSome item guard began
      (item.time, guard, napsRead, (rewrite readIs, itemIs), each)))

--| `guard`'s naps, read one after another, are the naps the spec finds
--| in them, whatever follows.
theorem napsRecorded ∀ (guard: GuardId) (napsRead rest: List Record) (naps: List Nap)
    (each: Parse.Each (NapRead guard) napsRead naps):
    recordedNaps (Some guard) (napsRead ++ rest) = naps ++ recordedNaps (Some guard) rest :=
  match naps with
    | [] => rewrite each
    | [nap, ..more] =>
      let (first, restRead, split, (sleep, wake, firstIs, napIs), others) := each
      rewrite split, firstIs, napIs, napsRecorded guard restRead rest more others

--| Shifts read one after another hold the naps the spec finds in them,
--| whoever was on duty before.
theorem shiftsRecorded ∀ (onDuty: Option GuardId) (read: List Record) (shifts: List (List Nap))
    (each: Parse.Each ShiftRead read shifts):
    recordedNaps onDuty read = shifts.flatMap (naps => naps) :=
  match shifts with
    | [] => rewrite each
    | [naps, ..more] =>
      let (first, restRead, split, (time, guard, napsRead, firstIs, napsEach), others) := each
      rewrite split,
          firstIs,
          napsRecorded guard napsRead restRead naps napsEach,
          shiftsRecorded (Some guard) restRead more others

--| A run of `reconstructNaps` that gave naps parsed the sorted records
--| into shifts, and the naps are theirs, in order.
theorem reconstructNapsParsed ∀ (records: List Record) (naps: List Nap)
    (reconstructed: Fail.toResult (() => reconstructNaps records) = Ok naps):
    ∃ (shifts: List (List Nap)) => Parse.whole records.sort (() => Parse.many shift) = Ok shifts
      ∧ naps = shifts.flatMap (naps => naps) :=
  match parsed: Parse.whole records.sort (() => Parse.many shift) with
    | Ok shifts => (shifts, byComputing, (Result.okInjective reconstructed).flipped)

--| The naps are the ones the log records: each `falls asleep` followed at
--| once by `wakes up`, in time order, belonging to the guard whose shift
--| began most recently (`Spec.recordedNaps`).
--| Proof idea: the parse reads the sorted log as shifts of naps
--| (`readsShift`, `readsNap`, through std's `Parse.wholeReads`), and by
--| induction over the shifts and then their naps (`shiftsRecorded`,
--| `napsRecorded`) the spec's walk over the same records finds exactly
--| those naps.
theorem reconstructNapsRecorded ∀ (records: List Record) (naps: List Nap)
    (reconstructed: Fail.toResult (() => reconstructNaps records) = Ok naps):
    naps = recordedNaps None records.sort :=
  let (shifts, parsed, flat) := reconstructNapsParsed records naps reconstructed
  let each: Parse.Each ShiftRead records.sort shifts :=
    Parse.wholeReads records.sort (() => Parse.many shift) _ shifts (Parse.readsMany shift ShiftRead readsShift) parsed
  rewrite flat, shiftsRecorded None records.sort shifts each
