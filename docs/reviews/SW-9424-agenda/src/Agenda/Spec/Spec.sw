namespace Agenda.Spec
import Agenda (..)
import Std (Date, List, Nat)

--| Whether one of the intervals holds `minute`.
def covered (intervals: List Interval) (minute: Nat): Bool := intervals.any (.holds minute)

--| Whether the first of `intervals`, if there is one, starts later than `stop`.
def StartAfter (stop: Nat): List Interval → Prop
  | [] => Unit
  | [next, .._] => stop < next.start

--| Whether the intervals come in order with a gap between each two, and none
--| is empty.
def Apart: List Interval → Prop
  | [] => Unit
  | [one, ..rest] => one.start < one.stop ∧ StartAfter one.stop rest ∧ Apart rest

--| Each date is before all the later ones, so none comes twice.
def Rising (dates: List Date): Prop := List.Pairwise (earlier later => earlier < later) dates

--| (a) It doesn't matter which of two intervals is asked.
theorem overlapSymmetric ∀ (a b: Interval): a.overlaps b = b.overlaps a :=
  rewrite (arithmetic: Nat.max a.start b.start = Nat.max b.start a.start),
      (arithmetic: Nat.min a.stop b.stop = Nat.min b.stop a.stop)

--| (a) Two intervals overlap exactly when some minute is in both.
theorem overlapSharesMinute ∀ (a b: Interval): a.overlaps b ↔ (∃ (minute: Nat) => a.holds minute ∧ b.holds minute) :=
  overlapMinute a b

--| (b) Merging keeps exactly the minutes covered.
theorem mergeKeepsMinutes ∀ (busy: List Interval) (minute: Nat):
    covered (Interval.merge busy) minute = covered busy minute :=
  mergeCovers busy minute

--| (c) The merged list is in order and its intervals are disjoint, and don't
--| even touch.
theorem mergedIsApart ∀ (busy: List Interval): Apart (Interval.merge busy) := mergeApart busy

--| The free time between 09:00 and 17:00, of whatever length.
def freeTime (busy: List Interval): List Interval := Interval.gaps dayStart dayEnd (Interval.merge busy)

--| (d) A minute between 09:00 and 17:00 is either busy or free, and not both.
theorem busyOrFree ∀ (busy: List Interval) (minute: Nat)
    (morning: dayStart ≤ minute)
    (evening: minute < dayEnd):
    covered (freeTime busy) minute = !covered busy minute :=
  rewrite gapsComplement dayStart dayEnd (Interval.merge busy) minute (mergeApart busy) morning evening,
      mergeCovers busy minute

--| (d) `agenda free` lists the free times that are long enough, and only those.
theorem freeListsGaps ∀ (events: List Event) (date: Date) (minutes: Nat) (gap: Interval):
    gap ∈ free events date minutes ↔ gap ∈ freeTime (taken events date) ∧ minutes ≤ gap.length :=
  List.memFilter

--| (e, f) "Every N days": a date is given for a range exactly when it is in the
--| range and the specification picks it.
theorem dailyDates ∀ (every: Nat) (first from to date: Date):
    date ∈ (Daily every).dates first from to ↔ picks (Daily every) first date ∧ from ≤ date ∧ date ≤ to :=
  let means := datesMean (Daily every) (_ => True) (dailyPeriodic every) first from to date
  {
    forward = h =>
      let ((start, low, high), _, step) := means.forward h
      (Both start step, low, high),
    backward = h =>
      let (pick, low, high) := h
      means.backward ((pick.left.read, low, high), byComputing, pick.right)
  }

--| (e) They come in rising order.
theorem dailyRises ∀ (every: Nat) (first from to: Date): Rising ((Daily every).dates first from to) :=
  datesRise (Daily every) (_ => True) (dailyPeriodic every) first from to

--| (g) The same for "every N weeks on these days".
theorem weeklyDates ∀ (every: Nat) (on: List Date.Weekday) (first from to date: Date):
    date ∈ (Weekly every on).dates first from to ↔ picks (Weekly every on) first date ∧ from ≤ date ∧ date ≤ to :=
  let means :=
    datesMean (Weekly every on) (date => on.contains date.weekday) (weeklyPeriodic every on) first from to date
  {
    forward = h =>
      let ((start, low, high), day, step) := means.forward h
      (Both start (Both day step), low, high),
    backward = h =>
      let (pick, low, high) := h
      means.backward ((pick.left.read, low, high), pick.right.left, pick.right.right)
  }

--| (g) They come in rising order.
theorem weeklyRises ∀ (every: Nat) (on: List Date.Weekday) (first from to: Date):
    Rising ((Weekly every on).dates first from to) :=
  datesRise (Weekly every on) (date => on.contains date.weekday) (weeklyPeriodic every on) first from to

--| A date whose text is ten characters.
def DateFits (date: Date): Prop := 1 ≤ date.year ∧ date.year ≤ 9999

--| A rule the reader takes: no step of 0, some weekday, a day some month has.
def RuleFits (rule: Rule): Prop := match rule with
  | Daily every => every ≠ 0
  | Weekly every on => every ≠ 0 ∧ on ≠ []
  | MonthDay every day => every ≠ 0 ∧ 1 ≤ day ∧ day ≤ 31
  | MonthWeekday every _ _ => every ≠ 0

def RepetitionFits (repetition: Repetition): Prop :=
  RuleFits repetition.rule
    ∧ (match repetition.ending with
      | Until last => DateFits last
      | _ => Unit)
    ∧ List.All DateFits repetition.except

--| What an event must be for its line to be one the reader takes. The title has
--| no spaces round it, isn't empty and has no `|`.
def EventFits (event: Event): Prop :=
  (event.title.trim = event.title ∧ event.title ≠ "" ∧ '|' ∉ event.title.toList)
    ∧ DateFits event.first
    ∧ (event.time.start ≤ event.time.stop ∧ event.time.start ≤ 1440 ∧ event.time.stop ≤ event.time.start + 1440)
    ∧ (match event.repeats with
      | None => Unit
      | Some repetition => RepetitionFits repetition)

--| (h) An event printed in the file's format is read back as that event.
theorem readsBack ∀ (event: Event) (fits: EventFits event): Event.read event.line = Ok event := eventBack event fits

--| What an event takes of the next day is what it holds a day later.
theorem afterMidnightHolds ∀ (interval: Interval) (minute: Nat):
    interval.afterMidnight.holds minute = interval.holds (minute + 1440) :=
  cases
