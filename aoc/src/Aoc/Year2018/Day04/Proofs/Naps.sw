--| The naps `reconstructNaps` gives are the ones the log records
--| (`reconstructNapsRecorded`), and the order the records come in doesn't
--| change them (`reconstructNapsPerm`).

namespace Aoc.Year2018.Day04.Proofs
import Aoc.Year2018.Day04 (..)
import Aoc.Year2018.Day04.Spec (..)
import Std (Bool, Eq, Fail, List, Nat, Option, Parse, Result)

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

--| A nap that keeps the rules, a `falls asleep` then a `wakes up` in the
--| same midnight hour, is read as the nap between them.
theorem runsNap ∀ (guard: GuardId) (sleep wake: Timestamp) (rest: List Record)
    (sleepHour: sleep.hour = 0)
    (wakeHour: wake.hour = 0) (sameDay: sleep.sameDay wake):
    Parse.Runs (() => nap guard) [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }] rest {
      guard,
      asleep = sleep.minute,
      awake = wake.minute
    } :=
  Parse.runsBind _ _
    [{ time = sleep, event = FallsAsleep }]
    [{ time = wake, event = WakesUp }] _
    rest
    sleep _
    byComputing
    (Parse.runsOne _ _ _ sleep _ byComputing)
    (Parse.runsBind _ _
      [{ time = wake, event = WakesUp }]
      [] _
      rest
      wake _
      (Eq.flipped (List.appendNil _))
      (Parse.runsOne _ _ _ wake _ byComputing)
      (Parse.runsIf _ _ _ [] rest _ (outside => arithmetic) (inside =>
        Parse.runsIf _ _ _ [] rest _ (apart => byFacts) (together => Parse.runsPure _ rest))))

--| No nap starts at a `begins shift` record.
theorem declinesNapShift ∀ (guard: GuardId) (time: Timestamp) (began: GuardId) (rest: List Record):
    Parse.Declines (() => nap guard) [{ time, event = BeginsShift began }, ..rest] :=
  Parse.declinesBind _ _ _ (Parse.declinesOne _ _ _ rest byComputing)

--| The start of a log of one `begins shift` record, for
--| `declinesNapShiftExample`.
def shiftStart: Parse.State Record := {
  at = { rest = [{ time = midnight, event = BeginsShift (GuardId 10) }], offset = 0, left = 1 },
  furthest = 0,
  expected = [],
  messages = []
}

--| The first minute of 1518-11-01's midnight hour.
def midnight: Timestamp := { year = 1518, month = 11, day = 1, hour = 0, minute = Minute 0 }

--| `declinesNapShift`'s hypotheses can hold together: from the start of a
--| log that opens with a shift, no nap is read.
theorem declinesNapShiftExample: Parse.runFrom shiftStart (() =>
      (Parse.optional (() => nap (GuardId 10)), Parse.mark()))
      = Ok (None, shiftStart.at) :=
  declinesNapShift (GuardId 10) midnight (GuardId 10) [] shiftStart byComputing byComputing

--| No nap starts at the end of the log.
theorem declinesNapEnd ∀ (guard: GuardId): Parse.Declines (() => nap guard) [] :=
  Parse.declinesBind _ _ _ (Parse.declinesOneEnd _ _)

--| No shift starts at the end of the log.
theorem declinesShiftEnd: Parse.Declines shift [] := Parse.declinesBind _ _ _ (Parse.declinesOneEnd _ _)

--| What can follow a shift's naps in a log that keeps the rules: the end,
--| or the next shift.
def ShiftNext (records: List Record): Prop :=
  records = []
    ∨ ∃ (time: Timestamp) (guard: GuardId) (more: List Record) => records
      = [{ time, event = BeginsShift guard }, ..more]

--| In a log that keeps the rules, `guard`'s naps are read one after another
--| up to the next shift or the end, and the rest still keeps the rules.
theorem napsRun ∀ (guard: GuardId) (records: List Record)
    (keeps: KeepsRules True records):
    ∃ (steps: List (List Record, Nap)) (after: List Record) => records = Parse.joinReads steps ++ after
      ∧ Parse.ManyRuns (() => nap guard) steps after
      ∧ KeepsRules True after
      ∧ ShiftNext after :=
  match records with
    | [] => ([], [], byComputing, declinesNapEnd guard, keeps, Inl byComputing)
    | [{ time, event = BeginsShift began }, ..more] => (
      [],
      [{ time, event = BeginsShift began }, ..more],
      byComputing,
      declinesNapShift guard time began more,
      keeps,
      Inr (time, began, more, byComputing)
    )
    | [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }, ..rest] =>
      let (_, sleepHour, wakeHour, sameDay, keepsRest) := keeps
      let (steps, after, split, many, keepsAfter, next) := napsRun guard rest keepsRest
      (
        [
          (
            [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }],
            { guard, asleep = sleep.minute, awake = wake.minute }
          ),
          ..steps
        ],
        after,
        (rewrite split),
        (
          List.consNotNil _ _,
          runsNap guard sleep wake (Parse.joinReads steps ++ after) sleepHour wakeHour sameDay,
          many
        ),
        keepsAfter,
        next
      )

--| A log that keeps the rules and starts at a shift or is empty is read as
--| shifts one after another, to the end. `fuel` bounds the log's length,
--| for the induction.
theorem shiftsRun ∀ (fuel: Nat) (records: List Record)
    (short: records.length ≤ fuel) (onDuty: Bool)
    (keeps: KeepsRules onDuty records)
    (next: ShiftNext records):
    ∃ (steps: List (List Record, List Nap)) => records = Parse.joinReads steps ∧ Parse.ManyRuns shift steps [] :=
  match next with
    | Inl empty => ([], (rewrite empty), declinesShiftEnd)
    | Inr (time, guard, more, shape) =>
      let keepsMore: KeepsRules True more := rewrite shape at keeps then keeps
      let (napSteps, after, split, many, keepsAfter, nextAfter) := napsRun guard more keepsMore
      match fuel with
        | Zero => rewrite shape at short then (Bool.falseNotTrue short).impossible
        | Succ less =>
          let lengths := List.lengthAppend (Parse.joinReads napSteps) after
          let afterShort: after.length ≤ less := rewrite shape, split at short then arithmetic [short, lengths]
          let (shifts, joined, manyShifts) := shiftsRun less after afterShort True keepsAfter nextAfter
          let manyNaps: Parse.ManyRuns (() => nap guard) napSteps (Parse.joinReads shifts ++ []) :=
            rewrite List.appendNil (Parse.joinReads shifts), <- joined then many
          (
            [([{ time, event = BeginsShift guard }, ..Parse.joinReads napSteps], Parse.stepValues napSteps), ..shifts],
            (rewrite shape, split, joined),
            (
              List.consNotNil _ _,
              Parse.runsBind _ _
                [{ time, event = BeginsShift guard }]
                (Parse.joinReads napSteps) _ _
                guard _
                byComputing
                (Parse.runsOne _ _ _ guard _ byComputing)
                (Parse.runsMany (() => nap guard) napSteps _ manyNaps),
              manyShifts
            )
          )

--| A log that keeps the rules from its start begins with a shift, or is
--| empty.
theorem keepsRulesShiftNext ∀ (records: List Record) (keeps: KeepsRules False records): ShiftNext records :=
  match records with
    | [] => Inl byComputing
    | [{ time, event = BeginsShift guard }, ..more] => Inr (time, guard, more, byComputing)
    | [{ time = sleep, event = FallsAsleep }, { time = wake, event = WakesUp }, ..rest] => byFacts

--| A log that keeps the rules is never refused: it gives the naps it
--| records.
--| Proof idea: such a log is shifts of naps from its first record
--| (`keepsRulesShiftNext`); by induction on its length each shift runs, its
--| naps running until the next shift or the end (`shiftsRun`, `napsRun`,
--| `runsNap`), so the whole parse succeeds, and `reconstructNapsRecorded`
--| says what it gives.
theorem reconstructNapsKeepsRules ∀ (records: List Record)
    (keeps: KeepsRules False records.sort):
    Fail.toResult (() => reconstructNaps records) = Ok (recordedNaps None records.sort) :=
  let (steps, joined, many) :=
    shiftsRun records.sort.length records.sort (Nat.leRefl _) False keeps (keepsRulesShiftNext records.sort keeps)
  let whole: Parse.whole records.sort (() => Parse.many shift) = Ok (Parse.stepValues steps) :=
    Parse.runsWhole _ _ _ (rewrite joined then Parse.runsMany shift steps [] many)
  let result: Fail.toResult (() => reconstructNaps records) = Ok ((Parse.stepValues steps).flatMap (naps => naps)) :=
    match parsed: Parse.whole records.sort (() => Parse.many shift) with | Ok shifts => rewrite Result.okInjective whole
  rewrite result, reconstructNapsRecorded records _ result
