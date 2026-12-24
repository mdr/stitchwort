-- A moment and a day as PostgreSQL writes them, and their readers, for the
-- columns `timestamptz` and `date` (Sql/Sql.sw has the instances).
-- docs/proposals/dates-and-times.md §4.2.

--| Part of a second as PostgreSQL writes it after the point: `places`
--| digits, without the zeros at the end. 500,000 microseconds are `5`.
def Sql.Times.fraction: (places: Nat) → (micros: Nat) → List Char
  | Zero, _ => []
  | Succ rest, micros =>
    if micros == 0 then []
    else [Nat.digitChar (micros / Nat.pow 10 rest), ..Sql.Times.fraction rest (micros % Nat.pow 10 rest)]

--| A moment after its day, as PostgreSQL writes it in UTC:
--| ` 14:08:01.5+00`.
def Sql.Times.clock (instant: Instant): List Char :=
  [' ', ..Date.twoDigits instant.hour]
    ++ [':', ..Date.twoDigits instant.minute]
    ++ [':', ..Date.twoDigits instant.second]
    ++ (if instant.microsecond == 0 then [] else ['.', ..Sql.Times.fraction 6 instant.microsecond])
    ++ ['+', '0', '0']

--| What stands for a moment or a day outside the years 1 to 9999, given
--| its number. The library's own queries and writes never send it, since
--| the value doesn't fit a column. A statement written by hand
--| (`Sql.Written`) can, and the database refuses it: it neither writes
--| this text nor takes it for a time.
def Sql.Times.outside (number: Int): Text :=
  Text.fromList (['o', 'u', 't', 's', 'i', 'd', 'e', ' ', '1', '-', '9', '9', '9', '9', ' '] ++ number.toText.toList)

--| The number in [`Sql.Times.outside`]'s text.
def Sql.Times.readOutside (text: Text): Option Int :=
  let ['o', 'u', 't', 's', 'i', 'd', 'e', ' ', '1', '-', '9', '9', '9', '9', ' ', ..digits] := text.toList else None
  (Text.fromList digits).toInt

--| Whether a day is in the years 1 to 9999, the ones a column can hold for
--| the library ([`Sql.Times.dayFitsIsYears`]).
-- Said of the day's number, not of `date.year`: every comparison in a query
-- holds this test, and a proof about a handler computes it for an unknown
-- day. The year of an unknown day is the whole calendar written out, once
-- for each place that uses it.
def Sql.Times.dayFits (date: Date): Bool := Int.neg 719162 ≤ date.days ∧ date.days ≤ 2932896

--| Whether a moment is in the years 1 to 9999 in UTC, the ones a column can
--| hold for the library ([`Sql.Times.momentFitsIsInTextRange`]).
-- Said of the microseconds, for the reason above.
def Sql.Times.momentFits (instant: Instant): Bool :=
  Int.neg 62135596800000000 ≤ instant.sinceEpoch ∧ instant.sinceEpoch ≤ 253402300799999999

--| A moment as PostgreSQL sends a `timestamptz` in a session whose time
--| zone is UTC, and as the library sends one: `2026-12-24 14:08:01.5+00`.
--| The offset is always there, so the session's zone never decides what
--| moment is meant.
def Sql.Times.moment (instant: Instant): Text :=
  if Sql.Times.momentFits instant then Text.fromList (instant.date.text.toList ++ Sql.Times.clock instant)
  else Sql.Times.outside instant.sinceEpoch

--| The moment a `timestamptz` cell names. Only what PostgreSQL writes in
--| UTC for the years 1 to 9999 is read: not `infinity`, a year ` BC`, a
--| year of five digits, or another offset than `+00`, which a session with
--| another time zone would send.
def Sql.Times.readClock (text: Text): Option Instant :=
  let [a, b, c, d, e, f, g, h, i, j, ' ', ..time] := text.toList else None
  (Date.read (Text.fromList [a, b, c, d, e, f, g, h, i, j])).flatMap (date =>
    match Instant.readTime date ['T', ..time] with
      | Some (instant, ['+', '0', '0']) => Some instant
      | _ => None)

--| The moment a text of [`Sql.Times.moment`] names.
def Sql.Times.readMoment (text: Text): Option Instant := match Sql.Times.readClock text with
  | Some instant => Some instant
  | None => (Sql.Times.readOutside text).map (sinceEpoch => { sinceEpoch })

--| A day as PostgreSQL sends a `date`, and as the library sends one:
--| `2026-12-24`.
def Sql.Times.day (date: Date): Text := if Sql.Times.dayFits date then date.text else Sql.Times.outside date.days

--| The day a text of [`Sql.Times.day`] names. Of what a database sends,
--| only days of the years 1 to 9999: not `infinity`, a year ` BC` or a
--| year of five digits.
def Sql.Times.readDay (text: Text): Option Date := match Date.read text with
  | Some date => Some date
  | None => (Sql.Times.readOutside text).map (days => { days })

--| A day fits when its year is 1 to 9999.
theorem Sql.Times.dayFitsIsYears ∀ (date: Date): Sql.Times.dayFits date ↔ (1 ≤ date.year ∧ date.year ≤ 9999) :=
  let years := Date.yearInDays date
  { forward = (fits => years.backward fits.read), backward = (inYears => arithmetic [years.forward inYears]) }

--| A moment fits when it has a text that [`Instant.read`] reads.
theorem Sql.Times.momentFitsIsInTextRange ∀ (instant: Instant): Sql.Times.momentFits instant ↔ instant.inTextRange :=
  let years := Date.yearInDays instant.date
  {
    forward = (fits => rewrite (years.backward arithmetic).left, (years.backward arithmetic).right),
    backward = (inRange => arithmetic [years.forward inRange.read])
  }

--| A fraction's digits are read back as its microseconds, on top of `sum`.
theorem Sql.Times.readFraction ∀ (places micros sum: Nat) (ending: List Char)
    (small: micros < Nat.pow 10 places)
    (stops: Instant.Stops ending):
    Instant.readFractionDigits (Nat.pow 10 places / 10) sum (Sql.Times.fraction places micros ++ ending)
      = Some (sum + micros, ending) :=
  match places with
    | Zero =>
      let zero: micros = 0 := arithmetic
      rewrite zero, stops.digits
    | Succ rest =>
      let power := Nat.pow 10 rest
      let positive: 0 < power := Nat.powPos 10 rest byComputing
      let worth: Nat.pow 10 (Succ rest) / 10 = power := arithmetic
      match none: micros == 0 with
        | True =>
          let zero: micros = 0 := none.read
          rewrite zero, stops.digits
        | False =>
          let digit := micros / power
          let isDigit: digit ≤ 9 := Nat.divLeOfLtMul micros 9 power arithmetic
          let left: micros % power < power := Nat.modLess micros power arithmetic
          let whole := Nat.divModEq micros power
          let sums: sum + digit * power + micros % power = sum + micros := arithmetic
          let isWorth: (power == 0) = False := arithmetic
          let later := Sql.Times.readFraction rest (micros % power) (sum + digit * power) ending left stops
          rewrite worth, Char.digitValueChar digit isDigit, isWorth, later, sums

--| The microseconds of a second, with their point if there are any, are
--| read back.
theorem Sql.Times.readFractionBack ∀ (micros: Nat) (ending: List Char)
    (small: micros < 1000000)
    (stops: Instant.Stops ending):
    Instant.readFraction ((if micros == 0 then [] else ['.', ..Sql.Times.fraction 6 micros]) ++ ending)
      = Some (micros, ending) :=
  match none: micros == 0 with
    | True =>
      let zero: micros = 0 := none.read
      rewrite zero then stops.none
    | False =>
      let isDigit: micros / 100000 ≤ 9 := arithmetic
      let read: Instant.readFractionDigits 100000 0 (Sql.Times.fraction 6 micros ++ ending) = Some (micros, ending) :=
        Sql.Times.readFraction 6 micros 0 ending small stops
      let shown: Sql.Times.fraction 6 micros
        = [Nat.digitChar (micros / 100000), ..Sql.Times.fraction 5 (micros % 100000)] :=
        rewrite none
      rewrite shown at read then
        (rewrite Char.digitValueChar (micros / 100000) isDigit at read then
          (rewrite Char.digitValueChar (micros / 100000) isDigit then read))

--| The clock of a moment is read back, on its day, as the moment.
theorem Sql.Times.readTimeBack ∀ (instant: Instant):
    Instant.readTime instant.date
      (['T', ..Date.twoDigits instant.hour]
        ++ [':', ..Date.twoDigits instant.minute]
        ++ [':', ..Date.twoDigits instant.second]
        ++ (if instant.microsecond == 0 then [] else ['.', ..Sql.Times.fraction 6 instant.microsecond])
        ++ ['+', '0', '0'])
      = Some (instant, ['+', '0', '0']) :=
  let (inHour, inMinute, inSecond, inMicro) := (Instant.partsAreTime instant).read
  let fraction: Instant.readFraction
    ((if instant.microsecond == 0 then [] else ['.', ..Sql.Times.fraction 6 instant.microsecond]) ++ ['+', '0', '0'])
    = Some (instant.microsecond, ['+', '0', '0']) :=
    Sql.Times.readFractionBack instant.microsecond ['+', '0', '0'] arithmetic {
      none = byComputing,
      digits = (_ _ => byComputing)
    }
  rewrite Date.readTwoDigits instant.hour arithmetic,
      Date.readTwoDigits instant.minute arithmetic,
      Date.readTwoDigits instant.second arithmetic,
      fraction,
      Instant.ofPartsParts instant

theorem Sql.Times.readOutsideBack ∀ (number: Int): Sql.Times.readOutside (Sql.Times.outside number) = Some number :=
  Text.toIntToText number

--| A text that reads as a clock reads as that moment.
theorem Sql.Times.readMomentOf ∀ (text: Text) (instant: Instant)
    (read: Sql.Times.readClock text = Some instant):
    Sql.Times.readMoment text = Some instant :=
  rewrite read

theorem Sql.Times.readDayOf ∀ (text: Text) (date: Date)
    (read: Date.read text = Some date):
    Sql.Times.readDay text = Some date :=
  rewrite read

theorem Sql.Times.readMomentOutside ∀ (number: Int):
    Sql.Times.readMoment (Sql.Times.outside number) = Some { sinceEpoch = number } :=
  rewrite Sql.Times.readOutsideBack number

theorem Sql.Times.readDayOutside ∀ (number: Int):
    Sql.Times.readDay (Sql.Times.outside number) = Some { days = number } :=
  rewrite Sql.Times.readOutsideBack number

--| What is written for a moment is read back as the moment.
theorem Sql.Times.readMomentBack ∀ (instant: Instant): Sql.Times.readMoment (Sql.Times.moment instant) = Some instant :=
  match fits: Sql.Times.momentFits instant with
    | True =>
      let inRange := ((Sql.Times.momentFitsIsInTextRange instant).forward fits).read
      let (a, b, c, d, e, f, g, h, i, j, ten) := Date.textIsTen instant.date inRange
      let isDate: Date.read (Text.fromList [a, b, c, d, e, f, g, h, i, j]) = Some instant.date :=
        rewrite <- ten then Date.readText instant.date inRange
      let read: Sql.Times.readClock (Text.fromList (instant.date.text.toList ++ Sql.Times.clock instant))
        = Some instant :=
        rewrite ten, isDate, Sql.Times.readTimeBack instant
      let written: Sql.Times.moment instant = Text.fromList (instant.date.text.toList ++ Sql.Times.clock instant) :=
        Eq.cong
          (fits =>
            if fits then Text.fromList (instant.date.text.toList ++ Sql.Times.clock instant)
            else Sql.Times.outside instant.sinceEpoch)
          fits
      Eq.trans (Eq.cong Sql.Times.readMoment written) (Sql.Times.readMomentOf _ instant read)
    | False =>
      let written: Sql.Times.moment instant = Sql.Times.outside instant.sinceEpoch :=
        Eq.cong
          (fits =>
            if fits then Text.fromList (instant.date.text.toList ++ Sql.Times.clock instant)
            else Sql.Times.outside instant.sinceEpoch)
          fits
      Eq.trans (Eq.cong Sql.Times.readMoment written) (Sql.Times.readMomentOutside instant.sinceEpoch)

--| What is written for a day is read back as the day.
theorem Sql.Times.readDayBack ∀ (date: Date): Sql.Times.readDay (Sql.Times.day date) = Some date :=
  match fits: Sql.Times.dayFits date with
    | True =>
      let written: Sql.Times.day date = date.text :=
        Eq.cong (fits => if fits then date.text else Sql.Times.outside date.days) fits
      Eq.trans
        (Eq.cong Sql.Times.readDay written)
        (Sql.Times.readDayOf date.text date (Date.readText date ((Sql.Times.dayFitsIsYears date).forward fits)))
    | False =>
      let written: Sql.Times.day date = Sql.Times.outside date.days :=
        Eq.cong (fits => if fits then date.text else Sql.Times.outside date.days) fits
      Eq.trans (Eq.cong Sql.Times.readDay written) (Sql.Times.readDayOutside date.days)
