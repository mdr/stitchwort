-- What is proved of `Date`, for every day there is: the calendar undoes
-- itself both ways, and a date's text is read back.
--
-- The calendar repeats every 400 years, so its law could be had by computing
-- all 146,097 days of one period, in 60 million steps. Here it is proved by
-- the shape of a period instead: four centuries of 25 four-year cycles of
-- four years, any of which may be a day short. That leaves `arithmetic` one
-- quotient at a time, and this whole file takes 7 million steps
-- (docs/proposals/dates-and-times.md §2.3).

--| Whether the year that starts in March has this day: day 365, the 366th,
--| is 29 February, which the next year has to have.
def Date.March.Fits (march: Date.March): Prop := march.day < 365 ∨ (march.day = 365 ∧ Date.isLeapYear (march.year + 1))

--| Whether `(year, month, day)` is a day of the calendar: [`Date.isDay`] of
--| the three together.
def Date.March.isCivil: (civil: (Int, Nat, Nat)) → Bool
  | (year, month, day) => Date.isDay year month day

--| `inPeriod` days into a 400-year period is `century` full centuries,
--| `cycle` full four-year cycles, `year` full years and `day` days.
type Date.March.Parts (inPeriod century cycle year day: Nat): Prop = {
  sum: inPeriod = century * 36524 + cycle * 1461 + year * 365 + day,
  small: century ≤ 3 ∧ cycle ≤ 24 ∧ year ≤ 3,
  -- A 366th day comes only at the end of a cycle that ends in a leap year.
  inYear: day < 365 ∨ (day = 365 ∧ year = 3 ∧ (cycle < 24 ∨ century = 3))
}

--| The divisions in [`Date.March.ofDays`] find a day's parts.
theorem Date.March.splitPeriod ∀ (inPeriod century cycle year day: Nat)
    (within: inPeriod < 146097)
    (isCentury: century = Nat.min 3 (inPeriod / 36524))
    (isCycle: cycle = (inPeriod - century * 36524) / 1461)
    (isYear: year = Nat.min 3 ((inPeriod - century * 36524 - cycle * 1461) / 365))
    (isDay: day = inPeriod - century * 36524 - cycle * 1461 - year * 365):
    Date.March.Parts inPeriod century cycle year day :=
  let sum: inPeriod = century * 36524 + cycle * 1461 + year * 365 + day := arithmetic
  let small: century ≤ 3 ∧ cycle ≤ 24 ∧ year ≤ 3 := (arithmetic, arithmetic, arithmetic)
  let atMost: day ≤ 365 := arithmetic
  let lastYear: day = 365 → year = 3 := full => arithmetic
  let leapCycle: day = 365 → cycle < 24 ∨ century = 3 := full => arithmetic
  match short: day < 365 with
    | True => { sum, small, inYear = Inl short }
    | False =>
      let full: day = 365 := arithmetic
      { sum, small, inYear = Inr (full, lastYear full, leapCycle full) }

--| Every year is some periods of 400 years, then centuries, cycles and
--| years.
theorem Date.March.yearParts ∀ (year: Int):
    ∃ (period: Int) (century cycle rest: Nat) => (century ≤ 3 ∧ cycle ≤ 24 ∧ rest ≤ 3)
      ∧ year = period * 400 + (century * 100 + cycle * 4 + rest).toInt :=
  let inPeriod := year.modNat 400
  (
    year / 400,
    inPeriod / 100,
    inPeriod % 100 / 4,
    inPeriod % 100 % 4,
    (arithmetic [Int.modNatLt year 400], arithmetic, arithmetic),
    arithmetic [Int.modNatToInt year 400]
  )

--| The three divisions that count the leap days before a year, from the
--| year's parts.
theorem Date.March.leapCounts ∀ (period: Int) (century cycle rest: Nat)
    (small: century ≤ 3 ∧ cycle ≤ 24 ∧ rest ≤ 3):
    (period * 400 + (century * 100 + cycle * 4 + rest).toInt) / 4 = period * 100 + (century * 25 + cycle).toInt
      ∧ (period * 400 + (century * 100 + cycle * 4 + rest).toInt) / 100 = period * 4 + century.toInt
      ∧ (period * 400 + (century * 100 + cycle * 4 + rest).toInt) / 400 = period :=
  (arithmetic, arithmetic, arithmetic)

--| The year after a cycle's last one is a leap year, unless it ends a
--| century that isn't the period's last.
theorem Date.March.leapNext ∀ (period: Int) (century cycle: Nat)
    (small: century ≤ 3 ∧ cycle ≤ 24)
    (place: cycle < 24 ∨ century = 3):
    Date.isLeapYear (period * 400 + (century * 100 + cycle * 4 + 3).toInt + 1) :=
  arithmetic

--| Only those years are followed by a leap year.
theorem Date.March.leapNextOnly ∀ (period: Int) (century cycle rest: Nat)
    (small: century ≤ 3 ∧ cycle ≤ 24 ∧ rest ≤ 3)
    (leap: Date.isLeapYear (period * 400 + (century * 100 + cycle * 4 + rest).toInt + 1)):
    rest = 3 ∧ (cycle < 24 ∨ century = 3) :=
  arithmetic

theorem Date.March.centuryOf ∀ (century cycle year day: Nat)
    (small: century ≤ 3 ∧ cycle ≤ 24 ∧ year ≤ 3)
    (inYear: day < 365 ∨ (day = 365 ∧ year = 3 ∧ (cycle < 24 ∨ century = 3))):
    Nat.min 3 ((century * 36524 + cycle * 1461 + year * 365 + day) / 36524) = century :=
  arithmetic

theorem Date.March.cycleOf ∀ (cycle year day: Nat)
    (small: year ≤ 3)
    (inYear: day < 365 ∨ (day = 365 ∧ year = 3)):
    (cycle * 1461 + year * 365 + day) / 1461 = cycle :=
  arithmetic

theorem Date.March.yearOf ∀ (year day: Nat)
    (small: year ≤ 3)
    (inYear: day < 365 ∨ (day = 365 ∧ year = 3)):
    Nat.min 3 ((year * 365 + day) / 365) = year :=
  arithmetic

theorem Date.March.periodOf ∀ (period: Int) (inPeriod: Nat)
    (within: inPeriod < 146097):
    (period * 146097 + inPeriod.toInt) / 146097 = period
      ∧ (period * 146097 + inPeriod.toInt).modNat 146097 = inPeriod :=
  (arithmetic, arithmetic [Int.modNatToInt (period * 146097 + inPeriod.toInt) 146097])

--| The place of the day that is so many periods, centuries, cycles, years
--| and days on: each division takes off one part.
theorem Date.March.ofDaysAt ∀ (days period: Int) (century cycle year day: Nat)
    (small: century ≤ 3 ∧ cycle ≤ 24 ∧ year ≤ 3)
    (inYear: day < 365 ∨ (day = 365 ∧ year = 3 ∧ (cycle < 24 ∨ century = 3)))
    (sum: days + 719468 = period * 146097 + (century * 36524 + cycle * 1461 + year * 365 + day).toInt):
    Date.March.ofDays days = { year = period * 400 + (century * 100 + cycle * 4 + year).toInt, day } :=
  let (isPeriod, isRest) := Date.March.periodOf period (century * 36524 + cycle * 1461 + year * 365 + day) arithmetic
  let lessCenturies: century * 36524 + cycle * 1461 + year * 365 + day - century * 36524
    = cycle * 1461 + year * 365 + day :=
    arithmetic
  let lessCycles: cycle * 1461 + year * 365 + day - cycle * 1461 = year * 365 + day := arithmetic
  let lessYears: year * 365 + day - year * 365 = day := arithmetic
  rewrite sum,
      isPeriod,
      isRest,
      Date.March.centuryOf century cycle year day small inYear,
      lessCenturies,
      Date.March.cycleOf cycle year day arithmetic arithmetic,
      lessCycles,
      Date.March.yearOf year day arithmetic arithmetic,
      lessYears

--| A place's day number gives the place back.
theorem Date.March.ofDaysToDays ∀ (march: Date.March) (fits: march.Fits): Date.March.ofDays march.toDays = march :=
  match march with
    | { year, day } =>
      let (period, century, cycle, rest, small, parts) := Date.March.yearParts year
      let (byFour, byHundred, byFourHundred) := Date.March.leapCounts period century cycle rest small
      let inYear: day < 365 ∨ (day = 365 ∧ rest = 3 ∧ (cycle < 24 ∨ century = 3)) :=
        match (rewrite parts at fits then fits) with
          | Inl short => Inl short
          | Inr (full, leap) => Inr (full, Date.March.leapNextOnly period century cycle rest small leap)
      rewrite parts then Date.March.ofDaysAt _ period century cycle rest day small inYear arithmetic

--| A day number's place has that day number, and is a day its year has.
theorem Date.March.toDaysOfDays ∀ (days: Int): (Date.March.ofDays days).toDays = days ∧ (Date.March.ofDays days).Fits :=
  let period := (days + 719468) / 146097
  let inPeriod := (days + 719468).modNat 146097
  let century := Nat.min 3 (inPeriod / 36524)
  let cycle := (inPeriod - century * 36524) / 1461
  let year := Nat.min 3 ((inPeriod - century * 36524 - cycle * 1461) / 365)
  let day := inPeriod - century * 36524 - cycle * 1461 - year * 365
  let { sum = parts, small, inYear } :=
    Date.March.splitPeriod inPeriod century cycle year day
      (Int.modNatLt _ 146097)
      byComputing
      byComputing
      byComputing
      byComputing
  let sum: days + 719468 = period * 146097 + (century * 36524 + cycle * 1461 + year * 365 + day).toInt :=
    arithmetic [Int.modNatToInt (days + 719468) 146097]
  let (byFour, byHundred, byFourHundred) := Date.March.leapCounts period century cycle year small
  rewrite Date.March.ofDaysAt days period century cycle year day small inYear sum then
    (
      arithmetic,
      match inYear with
        | Inl short => Inl short
        | Inr (full, last, place) =>
          Inr (full, rewrite last then Date.March.leapNext period century cycle (small.left, small.right.left) place)
    )

--| What is known of the month and day of a day that exists.
type Date.March.InMonth (month day: Nat): Prop = {
  monthFirst: 1 ≤ month,
  monthLast: month ≤ 12,
  dayFirst: 1 ≤ day,
  dayLast: day ≤ 31,
  -- From March on, the day comes before the next month starts.
  beforeNext: 2 < month → ((month - 3) * 153 + 2) / 5 + day ≤ ((month - 2) * 153 + 2) / 5
}

theorem Date.March.dayInMonth ∀ (year: Int) (month day: Nat) (real: Date.isDay year month day):
    Date.March.InMonth month day :=
  match month with
    | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => {
      monthFirst = arithmetic,
      monthLast = arithmetic,
      dayFirst = arithmetic,
      dayLast = arithmetic,
      beforeNext = (_ => arithmetic)
    }
    | 2 =>
      match leap: Date.isLeapYear year with
        | True | False => {
          monthFirst = arithmetic,
          monthLast = arithmetic,
          dayFirst = arithmetic,
          dayLast = arithmetic,
          beforeNext = (_ => arithmetic)
        }
    | _ => arithmetic

--| A place's year, month and day are a day of the calendar.
theorem Date.March.civilReal ∀ (year: Int) (day month: Nat)
    (isMonth: (day * 5 + 2) / 153 = month) (fits: Date.March.Fits { year, day }):
    (if month < 10 then Date.isDay year (month + 3) (day - (month * 153 + 2) / 5 + 1)
     else Date.isDay (year + 1) (month - 9) (day - (month * 153 + 2) / 5 + 1))
      = True :=
  match month with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => arithmetic
    | 11 =>
      match leap: Date.isLeapYear (year + 1) with
        | True | False => arithmetic
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))))))) => arithmetic

--| [`Date.March.civil`] with its month named.
theorem Date.March.civilAt ∀ (year: Int) (day month: Nat)
    (isMonth: (day * 5 + 2) / 153 = month):
    Date.March.civil { year, day }
      = (if month < 10 then (year, month + 3, day - (month * 153 + 2) / 5 + 1)
         else (year + 1, month - 9, day - (month * 153 + 2) / 5 + 1)) :=
  rewrite <- isMonth

--| The place found from a place's month and day is that place.
theorem Date.March.placeBack ∀ (year: Int) (day month: Nat)
    (isMonth: (day * 5 + 2) / 153 = month)
    (inYear: day ≤ 365):
    (if month < 10 then Date.March.ofCivil year (month + 3) (day - (month * 153 + 2) / 5 + 1)
     else Date.March.ofCivil (year + 1) (month - 9) (day - (month * 153 + 2) / 5 + 1))
      = { year, day } :=
  match early: month < 10 with
    | True =>
      let sameDay: (month * 153 + 2) / 5 + (day - (month * 153 + 2) / 5 + 1) - 1 = day := arithmetic
      rewrite sameDay
    | False =>
      let sameYear: year + 1 - 1 = year := arithmetic
      let late: month = 10 ∨ month = 11 := arithmetic
      match late with
        | Inl january =>
          let sameDay: 306 + (day - 306 + 1) - 1 = day := arithmetic
          rewrite january, sameYear, sameDay
        | Inr february =>
          let sameDay: 337 + (day - 337 + 1) - 1 = day := arithmetic
          rewrite february, sameYear, sameDay

--| A place is given back by its year, month and day, and they are a day of
--| the calendar.
theorem Date.March.ofCivilCivil ∀ (march: Date.March) (fits: march.Fits):
    Date.March.ofCivil march.civil.fst march.civil.snd.fst march.civil.snd.snd = march
      ∧ Date.isDay march.civil.fst march.civil.snd.fst march.civil.snd.snd :=
  match march with
    | { year, day } =>
      let month := (day * 5 + 2) / 153
      let back := Date.March.placeBack year day month byComputing arithmetic
      let real := Date.March.civilReal year day month byComputing fits
      rewrite Date.March.civilAt year day month byComputing then
        match early: month < 10 with
          | True | False => (back, real)

--| A real day's place has the year, month and day it was made from, and is
--| a day its year has.
theorem Date.March.civilOfCivil ∀ (year: Int) (month day: Nat) (real: Date.isDay year month day):
    (Date.March.ofCivil year month day).civil = (year, month, day) ∧ (Date.March.ofCivil year month day).Fits :=
  let { monthFirst, monthLast, dayFirst, beforeNext, .. } := Date.March.dayInMonth year month day real
  match month with
    | Succ (Succ (Succ later)) =>
      let fits: (later * 153 + 2) / 5 + day ≤ ((later + 1) * 153 + 2) / 5 := beforeNext arithmetic
      let place := (later * 153 + 2) / 5 + day - 1
      let isMonth: (place * 5 + 2) / 153 = later := arithmetic
      let early: later < 10 := arithmetic
      let sameDay: place - (later * 153 + 2) / 5 + 1 = day := arithmetic
      let civil: Date.March.civil { year, day = place } = (year, later + 3, day) :=
        rewrite Date.March.civilAt year place later isMonth, early, sameDay
      (civil, Inl arithmetic)
    | 1 =>
      let isMonth: ((306 + day - 1) * 5 + 2) / 153 = 10 := arithmetic
      let sameYear: year - 1 + 1 = year := arithmetic
      let sameDay: 306 + day - 1 - 306 + 1 = day := arithmetic
      let civil: Date.March.civil { year = year - 1, day = 306 + day - 1 } = (year, 1, day) :=
        rewrite Date.March.civilAt (year - 1) (306 + day - 1) 10 isMonth, sameYear, sameDay
      (civil, Inl arithmetic)
    | 2 =>
      let within: day ≤ 29 := match leap: Date.isLeapYear year with | True | False => arithmetic
      let isMonth: ((337 + day - 1) * 5 + 2) / 153 = 11 := arithmetic
      let sameYear: year - 1 + 1 = year := arithmetic
      let sameDay: 337 + day - 1 - 337 + 1 = day := arithmetic
      let civil: Date.March.civil { year = year - 1, day = 337 + day - 1 } = (year, 2, day) :=
        rewrite Date.March.civilAt (year - 1) (337 + day - 1) 11 isMonth, sameYear, sameDay
      let fits: Date.March.Fits { year = year - 1, day = 337 + day - 1 } := match leap: Date.isLeapYear year with
        | True =>
          match short: day < 29 with
            | True => Inl arithmetic
            | False => Inr (arithmetic, rewrite sameYear then leap)
        | False => Inl arithmetic
      (civil, fits)

--| A real day whose place is `march` makes the date of its day number.
theorem Date.March.dateOf ∀ (year: Int) (month day: Nat) (march: Date.March)
    (place: Date.March.ofCivil year month day = march) (real: Date.isDay year month day):
    Date.ofCivil year month day = Some { days = march.toDays } :=
  rewrite real, place

--| [`Date.ofCivil`] gives the date [`Date.of`] writes, for a day that exists.
theorem Date.ofCivilReal ∀ (year: Int) (month day: Nat) (real: Date.isDay year month day):
    Date.ofCivil year month day = Some (Date.of year month day) :=
  rewrite real

--| The year, month and day of a place make the date of its day number.
theorem Date.March.dateBack ∀ (march: Date.March) (fits: march.Fits):
    Date.ofCivil march.civil.fst march.civil.snd.fst march.civil.snd.snd = Some { days = march.toDays } :=
  let both := Date.March.ofCivilCivil march fits
  Date.March.dateOf march.civil.fst march.civil.snd.fst march.civil.snd.snd march both.left both.right

--| The year, month and day of a date make that date again: the calendar
--| undoes itself, for every day before and after 1970.
theorem Date.ofCivilCivil ∀ (date: Date): Date.ofCivil date.year date.month date.day = Some date :=
  let both := Date.March.toDaysOfDays date.days
  Eq.trans
    (Date.March.dateBack (Date.March.ofDays date.days) both.right)
    (Eq.cong (days => Some ({ days }: Date)) both.left)

--| A date made from a year, month and day has that year, month and day.
theorem Date.civilOf ∀ (year: Int) (month day: Nat) (real: Date.isDay year month day):
    (Date.of year month day).civil = (year, month, day) :=
  let (back, fits) := Date.March.civilOfCivil year month day real
  Eq.trans (Eq.cong (.civil) (Date.March.ofDaysToDays (Date.March.ofCivil year month day) fits)) back

--| A date's year, month and day are a day of the calendar: the month is 1 to
--| 12, and the day is one the month has that year.
theorem Date.civilIsDay ∀ (date: Date): Date.isDay date.year date.month date.day :=
  (Date.March.ofCivilCivil (Date.March.ofDays date.days) (Date.March.toDaysOfDays date.days).right).right

--| The first of a date's month has its year and month, and is the 1st.
theorem Date.civilFirstOfMonth ∀ (date: Date): date.firstOfMonth.civil = (date.year, date.month, 1) :=
  let day :=
    Bool.andIntro byComputing (Nat.leTrans _ _ _ (Bool.andLeft date.civilIsDay) (Bool.andRight date.civilIsDay))
  Date.civilOf date.year date.month 1 day

--| The first of a date's year has its year, and is 1 January.
theorem Date.civilFirstOfYear ∀ (date: Date): date.firstOfYear.civil = (date.year, 1, 1) :=
  Date.civilOf date.year 1 1 byComputing

--| Two dates have one first of the month exactly when they are of one month
--| of one year.
theorem Date.sameFirstOfMonth ∀ (date other: Date):
    date.firstOfMonth = other.firstOfMonth ↔ date.year = other.year ∧ date.month = other.month :=
  {
    forward = same =>
      let civil := calc (date.year, date.month, 1)
        _ = date.firstOfMonth.civil := date.civilFirstOfMonth.flipped
        _ = other.firstOfMonth.civil := Eq.cong (.civil) same
        _ = (other.year, other.month, 1) := other.civilFirstOfMonth
      Both (Eq.cong (.fst) civil) (Eq.cong (.snd.fst) civil),
    backward = (year, month) =>
      Eq.cong2 (year month => ({ days = (Date.March.ofCivil year month 1).toDays }: Date)) year month
  }

--| Adding the days until another date gives that date.
theorem Date.addDaysUntil ∀ (date later: Date): date.addDays (date.daysUntil later) = later :=
  Eq.cong (days => ({ days }: Date)) (Int.addSubCancel date.days later.days)

--| The date `count` days later is `count` days away.
theorem Date.daysUntilAdded ∀ (date: Date) (count: Int): date.daysUntil (date.addDays count) = count := arithmetic

--| Whole weeks later is the same day of the week.
theorem Date.weekdayRepeats ∀ (date: Date) (weeks: Int): (date.addDays (weeks * 7)).weekday = date.weekday :=
  let same: (date.days + weeks * 7).modNat 7 = date.days.modNat 7 :=
    arithmetic [Int.modNatToInt (date.days + weeks * 7) 7, Int.modNatToInt date.days 7]
  rewrite same

--| Two digits are read back as their number.
theorem Date.readTwoDigits ∀ (number: Nat)
    (small: number < 100):
    Text.readDigits 0 (Date.twoDigits number) = Some number :=
  let sum: number / 10 * 10 + number % 10 = number := arithmetic
  rewrite Char.digitValueChar (number / 10) arithmetic, Char.digitValueChar (number % 10) arithmetic, sum

--| A year's four digits are read back as the year.
theorem Date.readYearDigits ∀ (year: Nat)
    (small: year ≤ 9999):
    Text.readDigits 0 (Date.twoDigits (year / 100) ++ Date.twoDigits (year % 100)) = Some year :=
  let sum: ((year / 100 / 10 * 10 + year / 100 % 10) * 10 + year % 100 / 10) * 10 + year % 100 % 10 = year := arithmetic
  rewrite Char.digitValueChar (year / 100 / 10) arithmetic,
      Char.digitValueChar (year / 100 % 10) arithmetic,
      Char.digitValueChar (year % 100 / 10) arithmetic,
      Char.digitValueChar (year % 100 % 10) arithmetic,
      sum

--| A month or a day in a date's text is digits.
theorem Date.twoDigitsAllDigits ∀ (number: Nat): (Date.twoDigits number).all Char.isAsciiDigit := char among =>
  match among with
    | Inl same => rewrite <- same then Nat.digitCharIsDigit (number / 10)
    | Inr (Inl same) => rewrite <- same then Nat.digitCharIsDigit (number % 10)
    | Inr (Inr none) => none.impossible

--| A year in a date's text is digits, four of them or more.
theorem Date.yearDigitsAllDigits ∀ (count: Nat): (Date.yearDigits count).all Char.isAsciiDigit :=
  if small: count ≤ 9999 then
    rewrite (Date.yearDigits.eq.ifTrue count small) then
      List.allAppendTrue _ _ _ (Date.twoDigitsAllDigits (count / 100)) (Date.twoDigitsAllDigits (count % 100))
  else rewrite (Date.yearDigits.eq.ifFalse count (Bool.falseOfNotTrue _ small)) then Nat.toTextAllDigits count

--| Three numbers written as a date's text are read back as the date they
--| make.
theorem Date.readCivilText ∀ (year month day: Nat) (date: Date)
    (inRange: 1 ≤ year ∧ year ≤ 9999)
    (small: month < 100 ∧ day < 100)
    (made: Date.ofCivil year.toInt month day = Some date):
    Date.read (Date.civilText year.toInt month day) = Some date :=
  rewrite inRange.right,
      Date.readYearDigits year inRange.right,
      Date.readTwoDigits month small.left,
      Date.readTwoDigits day small.right,
      inRange.left,
      made

--| [`Date.readText`] with the date's year, month and day named.
theorem Date.readTextOf ∀ (date: Date) (year: Int) (month day: Nat)
    (is: date.civil = (year, month, day))
    (made: Date.ofCivil year month day = Some date)
    (inRange: 1 ≤ year ∧ year ≤ 9999)
    (inMonth: Date.March.InMonth month day):
    Date.read date.text = Some date :=
  match year with
    | OfNat count =>
      rewrite is then Date.readCivilText count month day date (arithmetic, arithmetic) (arithmetic, arithmetic) made
    | NegSucc _ => arithmetic

--| A date's text is read back as the date, for the years 1 to 9999, the
--| ones four digits can write.
theorem Date.readText ∀ (date: Date) (inRange: 1 ≤ date.year ∧ date.year ≤ 9999): Date.read date.text = Some date :=
  Date.readTextOf date date.year date.month date.day byComputing
    (Date.ofCivilCivil date)
    inRange
    (Date.March.dayInMonth date.year date.month date.day (Date.civilIsDay date))

--| Two characters read as digits after the number `before` are the last two
--| digits of what is read.
theorem Date.twoDigitsOfRead ∀ (before: Nat) (a b: Char) (number: Nat)
    (read: Text.readDigits before [a, b] = Some number):
    number / 100 = before ∧ Date.twoDigits (number % 100) = [a, b] :=
  match isA: a.digitValue, isB: b.digitValue with
    | Some tens, Some ones =>
      let (smallA, sameA) := Char.digitCharOfValue a tens isA
      let (smallB, sameB) := Char.digitCharOfValue b ones isB
      let is: (before * 10 + tens) * 10 + ones = number := Option.someInjective read
      let last: number % 100 % 10 = ones := arithmetic
      let first: number % 100 / 10 = tens := arithmetic
      (arithmetic, rewrite last, first, sameA, sameB)

--| Four characters read as a year are the year's four digits.
theorem Date.yearDigitsOfRead ∀ (a b c d: Char) (year: Nat)
    (read: Text.readDigits 0 [a, b, c, d] = Some year):
    Date.yearDigits year = [a, b, c, d] :=
  match isA: a.digitValue, isB: b.digitValue with
    | Some first, Some second =>
      let century := first * 10 + second
      let (small, front) := Date.twoDigitsOfRead 0 a b century (rewrite isA, isB)
      let (isCentury, back) := Date.twoDigitsOfRead century c d year read
      let whole: century % 100 = year / 100 := arithmetic
      let fits: (year ≤ 9999) = True := arithmetic
      rewrite whole at front then rewrite fits, back, front

--| A text that is read as a date is three numbers written as a date's text,
--| and they make that date. The converse of [`Date.readCivilText`].
theorem Date.civilTextOfRead ∀ (text: Text) (date: Date)
    (read: Date.read text = Some date):
    ∃ (year month day: Nat) => Date.ofCivil year.toInt month day = Some date
      ∧ Date.civilText year.toInt month day = text :=
  match text with
    | MkText [a, b, c, d, '-', e, f, '-', g, h] =>
      match isYear: Text.readDigits 0 [a, b, c, d], isMonth: Text.readDigits 0 [e, f], isDay: Text.readDigits 0 [g,
        h] with
        | Some year, Some month, Some day =>
          match first: 1 ≤ year with
            | True =>
              let years := Date.yearDigitsOfRead a b c d year isYear
              let (smallMonth, months) := Date.twoDigitsOfRead 0 e f month isMonth
              let (smallDay, days) := Date.twoDigitsOfRead 0 g h day isDay
              let wholeMonth: month % 100 = month := arithmetic
              let wholeDay: day % 100 = day := arithmetic
              rewrite wholeMonth at months then
                rewrite wholeDay at days then (year, month, day, read, rewrite years, months, days)

--| A date that [`Date.ofCivil`] makes has the year, month and day it was
--| made from.
theorem Date.civilOfMade ∀ (year: Int) (month day: Nat) (date: Date)
    (made: Date.ofCivil year month day = Some date):
    date.civil = (year, month, day) :=
  match real: Date.isDay year month day with
    | True => Eq.trans (Eq.cong Date.civil (Option.someInjective made)).flipped (Date.civilOf year month day real)

--| A text that is read as a date is that date's own text: a date has one
--| text that names it, and nothing else is read. The converse of
--| [`Date.readText`].
theorem Date.textOfRead ∀ (text: Text) (date: Date) (read: Date.read text = Some date): date.text = text :=
  let (year, month, day, made, written) := Date.civilTextOfRead text date read
  rewrite Date.civilOfMade year.toInt month day date made then written

--| The text of a date in the years 1 to 9999 is ten characters.
theorem Date.textIsTen ∀ (date: Date)
    (inRange: 1 ≤ date.year ∧ date.year ≤ 9999):
    ∃ (a b c d e f g h i j: Char) => date.text = Text.fromList [a, b, c, d, e, f, g, h, i, j] :=
  Date.civilTextIsTen date.year date.month date.day inRange

theorem Date.civilTextIsTen ∀ (year: Int) (month day: Nat)
    (inRange: 1 ≤ year ∧ year ≤ 9999):
    ∃ (a b c d e f g h i j: Char) => Date.civilText year month day = Text.fromList [a, b, c, d, e, f, g, h, i, j] :=
  match year with
    | OfNat count =>
      let small: (count ≤ 9999) = True := arithmetic
      (_, _, _, _, _, _, _, _, _, _, rewrite small)
    | NegSucc _ => arithmetic

--| A place in the calendar is in the years 1 to 9999 when its day number is
--| from -719162 to 2932896.
theorem Date.March.yearInDays ∀ (march: Date.March)
    (small: march.day ≤ 365):
    (1 ≤ march.civil.fst ∧ march.civil.fst ≤ 9999) ↔ (Int.neg 719162 ≤ march.toDays ∧ march.toDays ≤ 2932896) :=
  match march with
    | { year, day } =>
      match early: (day * 5 + 2) / 153 < 10 with
        | True =>
          let before: day < 306 := arithmetic
          { forward = (years => (arithmetic, arithmetic)), backward = (days => (arithmetic, arithmetic)) }
        | False =>
          let after: 306 ≤ day := arithmetic
          { forward = (years => (arithmetic, arithmetic)), backward = (days => (arithmetic, arithmetic)) }

--| The days of the years 1 to 9999, by their numbers: 1 January 1 is day
--| -719162, and 31 December 9999 is day 2932896. A test of `date.days`
--| computes nothing about the calendar, so it stays short in a proof about
--| any date.
theorem Date.yearInDays ∀ (date: Date):
    (1 ≤ date.year ∧ date.year ≤ 9999) ↔ (Int.neg 719162 ≤ date.days ∧ date.days ≤ 2932896) :=
  let (same, fits) := Date.March.toDaysOfDays date.days
  let small: (Date.March.ofDays date.days).day ≤ 365 := match fits with
    | Inl short => arithmetic
    | Inr (full, _) => arithmetic
  rewrite same at (Date.March.yearInDays (Date.March.ofDays date.days) small)

--| One date is before another when its number of days is less, so what
--| `arithmetic` knows of whole numbers can be used for dates.
theorem Date.lessIsDays ∀ (date later: Date): date < later ↔ date.days < later.days := {
  forward = less => Int.lessOfCompare date.days later.days less,
  backward = less => Int.compareOfLess date.days later.days less
}

--| One date is before another or the same when its number of days is no more.
--| [`Date.lessIsDays`] is the strict one.
theorem Date.leIsDays ∀ (date later: Date): date ≤ later ↔ date.days ≤ later.days := {
  forward = le =>
    if less: later.days < date.days then
      Void.impossible
        (Ord.lessIrrefl date (Ord.leLessTrans date later date le ((Date.lessIsDays later date).backward less)))
    else arithmetic,
  backward = le =>
    match Ord.lessOrLe later date with
      | Inl before => arithmetic [(Date.lessIsDays later date).forward before]
      | Inr same => same
}

--| Two dates are the same when their numbers of days are.
theorem Date.sameIsDays ∀ (date later: Date): date = later ↔ date.days = later.days :=
  { forward = same => Eq.cong (.days) same, backward = same => Eq.cong (days => ({ days }: Date)) same }

--| A date's text holds digits and `-` and nothing else, whatever its year.
theorem Date.civilTextChars ∀ (year: Int) (month day: Nat):
    (Date.civilText year month day).toList.all (c => c.isAsciiDigit || c == '-') :=
  let p: Char → Bool := c => c.isAsciiDigit || c == '-'
  let digits: ∀ (cs: List Char) => cs.all .isAsciiDigit → cs.all p := cs each =>
    List.allOfAll p cs (List.allOfMem _ cs (c member => rewrite List.allMember _ cs each c member))
  let years: ∀ (count: Nat) => (Date.yearDigits count).all p := count => digits _ (Date.yearDigitsAllDigits count)
  let dashed: ∀ (number: Nat) => ['-', ..Date.twoDigits number].all p := number =>
    List.allAppendTrue ['-'] (Date.twoDigits number) p byComputing (digits _ (Date.twoDigitsAllDigits number))
  let rest: (['-', ..Date.twoDigits month] ++ ['-', ..Date.twoDigits day]).all p :=
    List.allAppendTrue ['-', ..Date.twoDigits month] ['-', ..Date.twoDigits day] p (dashed month) (dashed day)
  match year with
    | OfNat count =>
      List.allAppendTrue
        (Date.yearDigits count)
        (['-', ..Date.twoDigits month] ++ ['-', ..Date.twoDigits day])
        p
        (years count)
        rest
    | NegSucc before =>
      List.allAppendTrue
        ['-']
        (Date.yearDigits (Succ before) ++ (['-', ..Date.twoDigits month] ++ ['-', ..Date.twoDigits day]))
        p
        byComputing
        (List.allAppendTrue
          (Date.yearDigits (Succ before))
          (['-', ..Date.twoDigits month] ++ ['-', ..Date.twoDigits day])
          p
          (years (Succ before))
          rest)

--| [`Date.civilTextChars`] for a date.
theorem Date.textChars ∀ (date: Date): date.text.toList.all (c => c.isAsciiDigit || c == '-') := match date.civil with
  | (year, month, day) => Date.civilTextChars year month day

--| A date's text holds no character but digits and `-`: no separator of a line
--| is in it, as [`Text.splitJoin`] asks. `Date.notMemText date '|' byDecision
--| byDecision`.
theorem Date.notMemText ∀ (date: Date) (c: Char) (digit: ¬c.isAsciiDigit) (dash: c ≠ '-'): c ∉ date.text.toList :=
  member =>
    let either := List.allMember _ _ (Date.textChars date) c member
    match either.read with
      | Inl isDigit => digit isDigit
      | Inr isDash => dash isDash.read

--| A date's text holds no blank, so it is one word of a line
--| ([`Text.wordsJoin`]).
theorem Date.textNoWhitespace ∀ (date: Date): ∀ (c ∈ date.text.toList) => ¬c.isWhitespace := c member =>
  let either := List.allMember _ _ (Date.textChars date) c member
  match either.read with
    | Inl isDigit => Char.notWhitespaceOfDigit c isDigit
    | Inr isDash => blank => (rewrite isDash.read at blank then cases)

--| A date's text is not empty, whatever its year.
theorem Date.textNotEmpty ∀ (date: Date): date.text.toList ≠ [] := match date.civil with
  | (year, month, day) => empty =>
    let later := ['-', ..Date.twoDigits month] ++ ['-', ..Date.twoDigits day]
    let dash: '-' ∈ (Date.civilText year month day).toList := match year with
      | OfNat count => List.memAppendRight '-' (Date.yearDigits count) later (Inl byComputing)
    (rewrite empty at dash then dash.impossible)
