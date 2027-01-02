-- The lemmas behind the statements about repetitions in `Spec.sw`.
namespace Agenda.Spec
import Agenda (..)
import Std (Bool, Date, Eq, Int, List, Nat, Option, Void, auto, byDecision)
import Std.Date.Weekday (..)

theorem multiplesAgree ∀ (q x s: Nat) (above: q * s ≤ x): (x - q * s) % s = x % s := calc (x - q * s) % s
  _ = (x - q * s + q * s) % s := (Nat.modAddMul (x - q * s) q s).flipped
  _ = x % s := rewrite (arithmetic: x - q * s + q * s = x)

theorem multipleFromLeast ∀ (step low x: Nat) (above: low ≤ x) (whole: x % step = 0): multipleFrom step low ≤ x :=
  match step with
    | Zero => rewrite Nat.mulZero ((low + 0 - 1) / 0)
    | Succ m =>
      let split: x = x / Succ m * Succ m := calc x
        _ = x / Succ m * Succ m + x % Succ m := Nat.divModEq x (Succ m)
        _ = x / Succ m * Succ m := rewrite whole then arithmetic
      let steps: (low + Succ m - 1) / Succ m ≤ x / Succ m := Nat.roundUpLe low m (x / Succ m) arithmetic
      calc multipleFrom (Succ m) low
        _ ≤ x / Succ m * Succ m := Nat.leMulRight _ _ (Succ m) steps
        _ = x := split.flipped

theorem multipleFromAbove ∀ (step low x: Nat)
    (at: multipleFrom step low ≤ x)
    (positive: step ≠ 0):
    low ≤ multipleFrom step low :=
  let Succ m := step else Void.impossible (positive byComputing)
  Nat.roundUpGe low m ((low + Succ m - 1) / Succ m) (Nat.leRefl _)

--| What the generator needs of a rule: that its dates in one period are those
--| in the period that fit the rule, in rising order, and that later dates are
--| in later periods.
type Periodic (rule: Rule) (fits: Date → Bool): Prop = {
  members: ∀ (period: Int) (date: Date) => date ∈ rule.datesIn period ↔ rule.periodOf date = period ∧ fits date,
  rising: ∀ (period: Int) => Rising (rule.datesIn period),
  later: ∀ (a b: Date) => a ≤ b → rule.periodOf a ≤ rule.periodOf b
}

-- Facts about units on their own, without dates in scope: beside a comparison
-- of dates `arithmetic` doesn't know what `toNat` is.

theorem unitsAfter ∀ (unit base: Int) (offset: Nat) (same: unit = base + offset.toInt): (unit - base).toNat = offset :=
  arithmetic

theorem unitsBefore ∀ (unit base: Int) (later: base ≤ unit): unit = base + (unit - base).toNat.toInt := arithmetic

theorem offsetsRise ∀ (a b base: Int) (order: a ≤ b): (a - base).toNat ≤ (b - base).toNat := arithmetic

theorem offsetInside ∀ (a b base: Int) (start: base ≤ a) (order: a ≤ b): (a - base).toNat < (b - base + 1).toNat :=
  arithmetic

theorem datesMean ∀ (rule: Rule) (fits: Date → Bool)
    (periodic: Periodic rule fits) (first from to date: Date):
    date ∈ rule.dates first from to
      ↔ (first ≤ date ∧ from ≤ date ∧ date ≤ to)
        ∧ fits date
        ∧ onStep rule.every (rule.periodOf first) (rule.periodOf date) :=
  {
    forward = h =>
      let (made, bounds) := List.memFilter.forward h
      let (offset, chosen, inPeriod) := List.memFlatMap.forward made
      let (same, fit) := (periodic.members _ date).forward inPeriod
      let (span, whole) := (List.memStepRange offset _ _ _).forward chosen
      let base := rule.periodOf first
      let units := unitsAfter _ _ _ same
      let step: (rule.periodOf date - base).toNat % rule.every = 0 :=
        rewrite units, <- multiplesAgree _ offset rule.every span.left then whole
      let (b1, b2, b3) := bounds
      ((b1.read, b2.read, b3.read), fit, step),
    backward = h =>
      let ((b1, b2, b3), fit, step) := h
      let base := rule.periodOf first
      let offset := (rule.periodOf date - base).toNat
      let whole: offset % rule.every = 0 := step.read
      let started := periodic.later first date b1
      let lowest := multipleFromLeast _ _ offset (offsetsRise _ _ base (periodic.later from date b2)) whole
      let inSpan := offsetInside _ _ base started (periodic.later date to b3)
      let period := unitsBefore _ base started
      List.memFilter.backward (
        List.memFlatMap.backward (
          offset,
          (List.memStepRange offset _ _ _).backward (
            (lowest, inSpan),
            rewrite multiplesAgree _ offset rule.every lowest then whole
          ),
          (periodic.members _ date).backward (period, fit)
        ),
        Both b1 (Both b2 b3)
      )
  }

--| The day `index` days after the Monday of week `week`.
def dayOfWeek (week: Int) (index: Nat): Date := { days = week * 7 - 3 + index.toInt }

theorem dayOfWeekDay ∀ (week: Int) (index: Nat): (dayOfWeek week index).weekday = (dayOfWeek 0 index).weekday :=
  let moved: dayOfWeek week index = (dayOfWeek 0 index).addDays (week * 7) := arithmetic
  rewrite moved, Date.weekdayRepeats (dayOfWeek 0 index) week

theorem dayOfWeekWeek ∀ (week: Int) (index: Nat) (h: index < 7): weekOf (dayOfWeek week index) = week :=
  (arithmetic: (week * 7 - 3 + index.toInt + 3) / 7 = week)

theorem splitWeek ∀ (days: Int):
    ((days + 3) % 7).toNat < 7 ∧ days = (days + 3) / 7 * 7 - 3 + ((days + 3) % 7).toNat.toInt :=
  (arithmetic, arithmetic)

theorem dayOfItsWeek ∀ (date: Date): ∃ (index: Nat) => index < 7 ∧ date = dayOfWeek (weekOf date) index :=
  let (small, days) := splitWeek date.days
  (((date.days + 3) % 7).toNat, small, arithmetic [days])

theorem placeOfWeekday ∀ (index: Nat) (weekday: Date.Weekday):
    (index, weekday) ∈ weekdays.withIndex ↔ index < 7 ∧ weekday = (dayOfWeek 0 index).weekday :=
  {
    forward = h => cases,
    backward = h =>
      let (small, same) := h
      let which: index ∈ [0, 1, 2, 3, 4, 5, 6] := arithmetic
      cases which then byDecision
  }

theorem dailyPeriodic ∀ (every: Nat): Periodic (Daily every) (_ => True) := {
  members = period date =>
    {
      forward = match
        | Inl same => (arithmetic [same], byComputing)
        | Inr none => Void.impossible none,
      backward = h => Inl (arithmetic [h.left])
    },
  rising = period => ((), ()),
  later = a b h => arithmetic
}

--| What `Rule.datesIn` does with each weekday and its place in the week.
def chosenDay (on: List Date.Weekday) (week: Int): (Nat, Date.Weekday) → Option Date := match some
  | (index, weekday) if on.contains weekday => dayOfWeek week index

theorem weekRises ∀ (on: List Date.Weekday) (week: Int): Rising ((Weekly 1 on).datesIn week) :=
  (List.pairwiseFilterMap _ (chosenDay on week) weekdays.withIndex).backward
    (List.pairwiseImplies
      (a b => a.fst < b.fst) _
      weekdays.withIndex
      (a _ b _ order u v fromA fromB =>
        match on.contains a.snd, on.contains b.snd with
          | True, True =>
            let uIs: dayOfWeek week a.fst = u := Option.someInjective fromA
            let vIs: dayOfWeek week b.fst = v := Option.someInjective fromB
            arithmetic)
      (byFacts))

theorem weeklyPeriodic ∀ (every: Nat) (on: List Date.Weekday):
    Periodic (Weekly every on) (date => on.contains date.weekday) :=
  {
    members = period date =>
      {
        forward = h =>
          let ((index, weekday), place, made) := (List.memFilterMap _ date _).forward h
          match chosen: on.contains weekday with
            | True =>
              let same: dayOfWeek period index = date := Option.someInjective made
              let (small, name) := (placeOfWeekday index weekday).forward place
              let named: date.weekday = weekday := calc date.weekday
                _ = (dayOfWeek period index).weekday := rewrite same
                _ = (dayOfWeek 0 index).weekday := dayOfWeekDay period index
                _ = weekday := name.flipped
              let week: weekOf date = period := rewrite <- same then dayOfWeekWeek period index small
              (week, rewrite named then chosen),
        backward = h =>
          let (week, fit) := h
          let (index, small, day) := dayOfItsWeek date
          let same: date = dayOfWeek period index := rewrite <- week then day
          let name: date.weekday = (dayOfWeek 0 index).weekday := calc date.weekday
            _ = (dayOfWeek period index).weekday := rewrite <- same
            _ = (dayOfWeek 0 index).weekday := dayOfWeekDay period index
          let made: (if on.contains date.weekday then Some (dayOfWeek period index) else None) = Some date :=
            rewrite fit then Eq.cong Some same.flipped
          (List.memFilterMap (chosenDay on period) date weekdays.withIndex).backward (
            (index, date.weekday),
            (placeOfWeekday index date.weekday).backward (small, name),
            made
          )
      },
    rising = weekRises on,
    later = a b h => (arithmetic: (a.days + 3) / 7 ≤ (b.days + 3) / 7)
  }

theorem datesRise ∀ (rule: Rule) (fits: Date → Bool)
    (periodic: Periodic rule fits) (first from to: Date):
    Rising (rule.dates first from to) :=
  List.pairwiseFilter _ _ _
    ((List.pairwiseFlatMap _ (offset => rule.datesIn (rule.periodOf first + offset.toInt)) _).backward (
      List.allOfMem _ _ (offset _ => periodic.rising _),
      List.pairwiseImplies
        (a b => a < b) _ _
        (x _ y _ order u inX v inY =>
          let (unitU, _) := (periodic.members _ u).forward inX
          let (unitV, _) := (periodic.members _ v).forward inY
          if u < v then auto
          let back: rule.periodOf v ≤ rule.periodOf u := periodic.later v u arithmetic
          arithmetic)
        (List.stepRangeRises _ _ _)
    ))
