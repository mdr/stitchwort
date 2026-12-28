--| `Date`: a day of the calendar, such as 24 December 2026, with no time
--| of day and no place.
--|
--|   import Std (Date)
--|
--|   def christmas: Date := Date.of 2026 12 25
--|
--|   test "a week before Christmas" := (christmas.addDays (-7)).text == "2026-12-18"
--|
--|   test "how long to wait" := (Date.of 2026 12 1).daysUntil christmas == 24
--|
--|   test "Christmas is on a Friday" := christmas.weekday == Date.Weekday.Friday
--|
--| Write a date you know with [`Date.of`], which doesn't compile for a day
--| that doesn't exist, such as 30 February. Numbers known only when the
--| program runs go through [`Date.ofCivil`], and text through
--| [`Date.read`]; both give an `Option`. Dates compare with `<`, `==` and
--| the rest, earlier first, and `"${date}"` is `2026-12-24`.
--|
--| The calendar is today's, the Gregorian one, carried on in both
--| directions for ever, also to the years before 1582 when it wasn't in use
--| yet. The year before year 1 is year 0, and the one before that is -1.
--|
--| What is proved, for every day there is (Date/Laws.sw): a date's
--| year, month and day make that date again (`Date.ofCivilCivil`), a date
--| made from three numbers has those numbers (`Date.civilOf`), a date's
--| text is read back as the date (`Date.readText`, for the years 1 to
--| 9999), and a text that is read as a date is that date's own text
--| (`Date.textOfRead`).
-- docs/proposals/dates-and-times.md §2.

--| A day of the calendar, held as how many days it is after 1 January 1970
--| (negative for the days before). So `date.days` is a plain number to
--| count with, and two dates are in the order of their `days`.
-- The field isn't hidden: every whole number is a day, so nothing can be
-- made that isn't a date, and proofs about counting days are arithmetic.
type Date = { days: Int }

--| Whether `year` has a 29 February: each year that 4 divides, but of the
--| years that end a century only those that 400 divides. 2000 and 2024 are
--| leap years, and 1900 and 2023 aren't.
def Date.isLeapYear (year: Int): Bool := year % 4 == 0 ∧ (year % 100 ≠ 0 ∨ year % 400 == 0)

--| How many days `month` (1 to 12) has in `year`: `Date.daysInMonth 2024 2`
--| is 29. A number that isn't a month has no days.
def Date.daysInMonth (year: Int) (month: Nat): Nat := match month with
  | 2 => if Date.isLeapYear year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

--| Whether the calendar has this day: `Date.isDay 2024 2 29` is `True`, and
--| `Date.isDay 2023 2 29` and `Date.isDay 2024 13 1` are `False`.
def Date.isDay (year: Int) (month day: Nat): Bool := 1 ≤ day ∧ day ≤ Date.daysInMonth year month

--| A day placed in a year that starts on 1 March: `day` 0 is 1 March of
--| `year`, and 306 is 1 January of the year after. How the library works
--| out the calendar; programs have no use for it.
-- A leap day is then the last day of its year, so it moves no other day,
-- and the months' lengths follow one formula: month `m`, counted from March
-- as 0, starts on day `(m * 153 + 2) / 5`.
-- The numbers are written on the right of `*` because the checker unfolds
-- `153 * m` for an unknown `m` into a sum of 153 parts.
type Date.March = { year: Int, day: Nat }

--| The place of a day given by its number, days since 1 January 1970.
-- 719468 is the number of days from 1 March of year 0 to 1 January 1970.
-- The calendar repeats every 400 years, 146097 days. The last of the four
-- centuries, and the last of the four years of a cycle, may be a day longer
-- than the others: `Nat.min 3` puts that day in it.
def Date.March.ofDays (days: Int): Date.March :=
  let shifted := days + 719468
  let inPeriod := shifted.modNat 146097
  let century := Nat.min 3 (inPeriod / 36524)
  let inCentury := inPeriod - century * 36524
  let cycle := inCentury / 1461
  let inCycle := inCentury - cycle * 1461
  let year := Nat.min 3 (inCycle / 365)
  { year = shifted / 146097 * 400 + (century * 100 + cycle * 4 + year).toInt, day = inCycle - year * 365 }

--| Days since 1 January 1970 of a place in the calendar.
def Date.March.toDays (march: Date.March): Int :=
  march.year * 365 + march.year / 4 - march.year / 100 + march.year / 400 + march.day.toInt - 719468

--| The place of a year, month and day as people count them.
def Date.March.ofCivil (year: Int) (month day: Nat): Date.March :=
  if month > 2 then { year, day = ((month - 3) * 153 + 2) / 5 + day - 1 }
  else { year = year - 1, day = ((month + 9) * 153 + 2) / 5 + day - 1 }

--| The year, month and day of a place, as people count them.
def Date.March.civil (march: Date.March): (Int, Nat, Nat) :=
  let month := (march.day * 5 + 2) / 153
  let day := march.day - (month * 153 + 2) / 5 + 1
  if month < 10 then (march.year, month + 3, day) else (march.year + 1, month - 9, day)

--| The date with this year, month (1 to 12) and day of the month:
--| `Date.of 2026 12 24`. A day that doesn't exist, as in
--| `Date.of 2026 2 30`, doesn't compile. For numbers the program only has
--| when it runs, use [`Date.ofCivil`].
def Date.of (year: Int) (month day: Nat) [auto real: Date.isDay year month day = True]: Date :=
  { days = (Date.March.ofCivil year month day).toDays }

--| The date with this year, month and day of the month, or `None` if there
--| is no such day: `Date.ofCivil 2023 2 29` is `None`.
def Date.ofCivil (year: Int) (month day: Nat): Option Date :=
  if Date.isDay year month day then Some (Date.of year month day) else None

--| The date's year, month (1 to 12) and day of the month, together:
--| `let (year, month, day) := date.civil`.
def Date.civil (date: Date): (Int, Nat, Nat) := (Date.March.ofDays date.days).civil

--| The date's year: `(Date.of 2026 12 24).year` is 2026.
def Date.year (date: Date): Int := date.civil.fst

--| The date's month, from 1 for January to 12 for December.
def Date.month (date: Date): Nat := date.civil.snd.fst

--| The day of the month, from 1: `(Date.of 2026 12 24).day` is 24.
def Date.day (date: Date): Nat := date.civil.snd.snd

--| The first day of the date's month: 1 December 2026 for the 24th. Dates
--| of one month share it, and no others do ([`Date.sameFirstOfMonth`]), so it
--| stands for the month, to group by or to compare. The next month's is
--| `(date.firstOfMonth.addDays 31).firstOfMonth`.
def Date.firstOfMonth (date: Date): Date :=
  let (year, month, _) := date.civil
  { days = (Date.March.ofCivil year month 1).toDays }

--| The first day of the date's year: 1 January 2026 for 24 December 2026.
def Date.firstOfYear (date: Date): Date := { days = (Date.March.ofCivil date.year 1 1).toDays }

--| The days of the week, in order from Monday, as ISO 8601 has them.
type Date.Weekday =
  | Monday
  | Tuesday
  | Wednesday
  | Thursday
  | Friday
  | Saturday
  | Sunday

--| The day of the week: `(Date.of 2026 12 24).weekday` is
--| `Date.Weekday.Thursday`.
-- 1 January 1970 was a Thursday.
def Date.weekday (date: Date): Date.Weekday := match date.days.modNat 7 with
  | 0 => Date.Weekday.Thursday
  | 1 => Date.Weekday.Friday
  | 2 => Date.Weekday.Saturday
  | 3 => Date.Weekday.Sunday
  | 4 => Date.Weekday.Monday
  | 5 => Date.Weekday.Tuesday
  | _ => Date.Weekday.Wednesday

--| The date `count` days later, or earlier for a negative `count`:
--| `(Date.of 2024 2 28).addDays 2` is 1 March 2024, and `date.addDays (-1)`
--| is the day before.
def Date.addDays (date: Date) (count: Int): Date := { days = date.days + count }

--| How many days after `date` the day `later` is: 1 from a day to the next
--| one, 0 from a day to itself, and negative if `later` is really earlier.
def Date.daysUntil (date later: Date): Int := later.days - date.days

--| `number` (under 100) as two digits: `07`.
def Date.twoDigits (number: Nat): List Char := [Nat.digitChar (number / 10), Nat.digitChar (number % 10)]

--| A count of years in four digits, or more if it needs them.
def Date.yearDigits (count: Nat): List Char :=
  if count ≤ 9999 then Date.twoDigits (count / 100) ++ Date.twoDigits (count % 100) else count.toText.toList

--| A year, month and day as [`Date.text`] writes them.
def Date.civilText (year: Int) (month day: Nat): Text :=
  let years := match year with
    | OfNat count => Date.yearDigits count
    | NegSucc before => ['-', ..Date.yearDigits (Succ before)]
  Text.fromList (years ++ ['-', ..Date.twoDigits month] ++ ['-', ..Date.twoDigits day])

--| The date as `2026-12-24`: year, month and day in ISO 8601's order, with
--| zeros in front, so that texts of the years 0 to 9999 sort as their dates
--| do. A later year takes the digits it needs, and a year before 0 has a
--| `-` in front (`-0044-03-15`).
def Date.text (date: Date): Text :=
  let (year, month, day) := date.civil
  Date.civilText year month day

--| The date that a text such as `2026-12-24` names, or `None`. Only what
--| [`Date.text`] writes for the years 1 to 9999 is read: four digits, two
--| and two, with `-` between and nothing around them, and a day that
--| exists. `2026-2-3`, `24/12/2026`, `2026-02-30` and `0000-01-01` are
--| `None`.
def Date.read (text: Text): Option Date :=
  let [a, b, c, d, '-', e, f, '-', g, h] := text.toList else None
  match (Text.readDigits 0 [a, b, c, d], Text.readDigits 0 [e, f], Text.readDigits 0 [g, h]) with
    | (Some year, Some month, Some day) => if 1 ≤ year then Date.ofCivil year.toInt month day else None
    | _ => None

--| A date shows as its text, `2026-12-24`, and not as the number it is held
--| as, which nobody can read: `"${date}"`, a failed test and a list of dates
--| all say which day is meant.
instance Date.instShow: Show Date := Show.fromText Date.text

test "Date.of: the day the count starts from, and the days about it" :=
  [Date.of 1970 1 1, Date.of 1970 1 2, Date.of 1969 12 31, Date.of 2026 12 24].map .days == [0, 1, -1, 20811]

test "Date.ofCivil: only days that exist" :=
  [
    (2024, 2, 29),
    (2000, 2, 29),
    (2023, 2, 29),
    (1900, 2, 29),
    (2026, 4, 31),
    (2026, 13, 1),
    (2026, 0, 1),
    (2026, 1, 0)
  ].map
    ((year, month, day) => (Date.ofCivil year month day).isSome)
    == [True, True, False, False, False, False, False, False]

test "Date.civil: the ends of months, years, centuries and the 400 years, and before 1970" :=
  [11016, 11017, 10956, 10957, -25509, -25508, -1, -719162, -719163, -719528, -719529].map (days =>
    ({ days = days }: Date).civil)
    == [
      (2000, 2, 29),
      (2000, 3, 1),
      (1999, 12, 31),
      (2000, 1, 1),
      (1900, 2, 28),
      (1900, 3, 1),
      (1969, 12, 31),
      (1, 1, 1),
      (0, 12, 31),
      (0, 1, 1),
      (-1, 12, 31)
    ]

test "Date.firstOfMonth and Date.firstOfYear: leap days, the end of a year, and before 1970" :=
  let firsts := (date: Date) => (date.firstOfMonth, date.firstOfYear)
  firsts (Date.of 2024 2 29) == (Date.of 2024 2 1, Date.of 2024 1 1)
    ∧ firsts (Date.of 2026 12 31) == (Date.of 2026 12 1, Date.of 2026 1 1)
    ∧ firsts (Date.of 1969 12 31) == (Date.of 1969 12 1, Date.of 1969 1 1)
    ∧ firsts (Date.of 1 1 1) == (Date.of 1 1 1, Date.of 1 1 1)
    ∧ firsts (Date.of (-44) 3 15) == (Date.of (-44) 3 1, Date.of (-44) 1 1)
    ∧ ((Date.of 2024 1 31).firstOfMonth.addDays 31).firstOfMonth == Date.of 2024 2 1

test "Date.weekday: a week from a Monday, and days before 1970" :=
  (List.range 0 7).map (count => ((Date.of 2026 12 21).addDays count.toInt).weekday)
    == [Date.Weekday.Monday, Date.Weekday.Tuesday, Date.Weekday.Wednesday, Date.Weekday.Thursday, Date.Weekday.Friday,
      Date.Weekday.Saturday, Date.Weekday.Sunday]
    ∧ (Date.of 1969 7 20).weekday == Date.Weekday.Sunday

test "Date.addDays and Date.daysUntil: across a leap day, and backwards" :=
  (Date.of 2024 2 28).addDays 2 == Date.of 2024 3 1
    ∧ (Date.of 2024 3 1).addDays (-1) == Date.of 2024 2 29
    ∧ (Date.of 2024 1 1).daysUntil (Date.of 2025 1 1) == 366
    ∧ (Date.of 2025 1 1).daysUntil (Date.of 2024 1 1) == -366

test "Date: earlier dates are less" :=
  Date.of 1969 12 31 < Date.of 1970 1 1
    ∧ [Date.of 2026 12 24, Date.of 1815 12 10, Date.of 2026 1 31].sort
      == [Date.of 1815 12 10, Date.of 2026 1 31, Date.of 2026 12 24]

test "Date.text: zeros in front, and years of other lengths" :=
  [Date.of 2026 12 24, Date.of 1 1 1, Date.of 9999 12 31, Date.of 12345 6 7, Date.of 0 1 1, Date.of (-44) 3 15].map
      Date.text
    == ["2026-12-24", "0001-01-01", "9999-12-31", "12345-06-07", "0000-01-01", "-0044-03-15"]

test "Date.read: what Date.text writes" :=
  ["2026-12-24", "0001-01-01", "9999-12-31", "2024-02-29"].map Date.read
    == [Some (Date.of 2026 12 24), Some (Date.of 1 1 1), Some (Date.of 9999 12 31), Some (Date.of 2024 2 29)]

test "Date.read: nothing else" :=
  ["", "2026-2-3", "24/12/2026", "2026-02-30", "2023-02-29", "0000-01-01", "12345-06-07", "-044-03-15", " 2026-12-24",
        "2026-12-24 ", "2026-12-24T14:08:01Z", "20261224", "2026-1२-24", "2026-13-01"].map Date.read
    == List.replicate 14 None

test "Date: shown as its text" :=
  "${Date.of 2026 12 24} ${[Date.of 2024 2 29]} ${(Date.of 2026 12 24).weekday}" == "2026-12-24 [2024-02-29] Thursday"
