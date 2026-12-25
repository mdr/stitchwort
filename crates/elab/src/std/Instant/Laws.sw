-- What is proved of `Instant`, for every moment before and after 1970: its
-- day and time of day make it again, and its text is read back.

--| A day and so many microseconds of it, taken apart again.
theorem Instant.dayOf ∀ (days: Int) (within: Nat)
    (inDay: within < 86400000000):
    (days * 86400000000 + within.toInt) / 86400000000 = days
      ∧ (days * 86400000000 + within.toInt).modNat 86400000000 = within :=
  (arithmetic, arithmetic [Int.modNatToInt (days * 86400000000 + within.toInt) 86400000000])

--| A moment made from a day and a time of day has that day and that time.
theorem Instant.partsOf ∀ (date: Date)
    (hour minute second microsecond: Nat) (real: Instant.isTime hour minute second microsecond):
    let instant := Instant.at date hour minute second (microsecond := microsecond)
    instant.date = date
      ∧ instant.hour = hour
      ∧ instant.minute = minute
      ∧ instant.second = second
      ∧ instant.microsecond = microsecond :=
  let (inHour, inMinute, inSecond, inMicro) := real.read
  let within := ((hour * 60 + minute) * 60 + second) * 1000000 + microsecond
  let (day, rest) := Instant.dayOf date.days within arithmetic
  let seconds: within / 1000000 = (hour * 60 + minute) * 60 + second := arithmetic
  let minutes: ((hour * 60 + minute) * 60 + second) / 60 = hour * 60 + minute := arithmetic
  let hours: (hour * 60 + minute) / 60 = hour := arithmetic
  (
    Eq.cong (days => ({ days }: Date)) day,
    rewrite rest, seconds, minutes then hours,
    rewrite rest, seconds, minutes then arithmetic,
    rewrite rest, seconds then arithmetic,
    rewrite rest then arithmetic
  )

--| A moment's hour, minute, second and microsecond are a time of day.
theorem Instant.partsAreTime ∀ (instant: Instant):
    Instant.isTime instant.hour instant.minute instant.second instant.microsecond :=
  arithmetic [Int.modNatLt instant.sinceEpoch 86400000000]

--| A moment's day and time of day make that moment again, before and after
--| 1970.
theorem Instant.ofPartsParts ∀ (instant: Instant):
    Instant.ofParts instant.date instant.hour instant.minute instant.second instant.microsecond = Some instant :=
  let whole := Int.modNatToInt instant.sinceEpoch 86400000000
  let same: instant.date.days * 86400000000
    + (((instant.hour * 60 + instant.minute) * 60 + instant.second) * 1000000 + instant.microsecond).toInt
    = instant.sinceEpoch :=
    arithmetic [whole]
  rewrite Instant.partsAreTime instant, same

--| One moment is before another when its microseconds are fewer, so what
--| `arithmetic` knows of whole numbers can be used for moments.
theorem Instant.lessIsMicros ∀ (instant later: Instant): instant < later ↔ instant.sinceEpoch < later.sinceEpoch := {
  forward = less => Int.lessOfCompare instant.sinceEpoch later.sinceEpoch less,
  backward = less => Int.compareOfLess instant.sinceEpoch later.sinceEpoch less
}

--| One moment is before another or the same when its microseconds are no
--| more. [`Instant.lessIsMicros`] is the strict one.
theorem Instant.leIsMicros ∀ (instant later: Instant): instant ≤ later ↔ instant.sinceEpoch ≤ later.sinceEpoch := {
  forward = le => Int.leOfCompare instant.sinceEpoch later.sinceEpoch le,
  backward = le => Int.compareOfLe instant.sinceEpoch later.sinceEpoch le
}

--| Two moments are the same when their microseconds are.
theorem Instant.sameIsMicros ∀ (instant later: Instant): instant = later ↔ instant.sinceEpoch = later.sinceEpoch := {
  forward = same => Eq.cong (.sinceEpoch) same,
  backward = same => Eq.cong (sinceEpoch => ({ sinceEpoch }: Instant)) same
}

--| A moment's date is a day exactly when it is at or after the day's first
--| moment and before the next day's.
theorem Instant.dateIsRange ∀ (instant: Instant) (day: Date):
    (instant.date == day)
      = ((Instant.at day 0 0 0).sinceEpoch ≤ instant.sinceEpoch
        && instant.sinceEpoch < (Instant.at (day.addDays 1) 0 0 0).sinceEpoch) :=
  let sameDay: (instant.date == day) = (instant.sinceEpoch / 86400000000 == day.days) := cases
  let range: (instant.sinceEpoch / 86400000000 == day.days)
    = (day.days * 86400000000 ≤ instant.sinceEpoch && instant.sinceEpoch < (day.days + 1) * 86400000000) :=
    match is: instant.sinceEpoch / 86400000000 == day.days, from: day.days * 86400000000
      ≤ instant.sinceEpoch, until: instant.sinceEpoch < (day.days + 1) * 86400000000 with
      | True, True, True => byComputing
      | True, True, False => Void.impossible arithmetic
      | True, False, _ => Void.impossible arithmetic
      | False, True, True => Void.impossible arithmetic
      | False, True, False => byComputing
      | False, False, _ => byComputing
  let start: (Instant.at day 0 0 0).sinceEpoch = day.days * 86400000000 := arithmetic
  let next: (Instant.at (day.addDays 1) 0 0 0).sinceEpoch = (day.days + 1) * 86400000000 := arithmetic
  rewrite sameDay, range, start, next

--| Going on by the time since an earlier moment reaches the later one.
theorem Instant.plusSince ∀ (instant earlier: Instant)
    (order: earlier.sinceEpoch ≤ instant.sinceEpoch):
    earlier.plus (instant.since earlier) = instant :=
  let same: earlier.sinceEpoch + (instant.sinceEpoch - earlier.sinceEpoch).toNat.toInt = instant.sinceEpoch :=
    arithmetic [Int.toIntToNat (instant.sinceEpoch - earlier.sinceEpoch) arithmetic]
  Eq.cong (sinceEpoch => ({ sinceEpoch }: Instant)) same

--| A moment `length` later is `length` after it.
theorem Instant.sincePlus ∀ (instant: Instant) (length: Duration): (instant.plus length).since instant = length :=
  let same: (instant.sinceEpoch + length.micros.toInt - instant.sinceEpoch).toNat = length.micros :=
    arithmetic [Int.toIntToNat (instant.sinceEpoch + length.micros.toInt - instant.sinceEpoch) arithmetic]
  Eq.cong (micros => ({ micros }: Duration)) same

--| Going back by a length undoes going on by it.
theorem Instant.minusPlus ∀ (instant: Instant) (length: Duration): (instant.plus length).minus length = instant :=
  let same: instant.sinceEpoch + length.micros.toInt - length.micros.toInt = instant.sinceEpoch := arithmetic
  Eq.cong (sinceEpoch => ({ sinceEpoch }: Instant)) same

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

--| What may follow the digits of a time: a `Z` or a sign, which the
--| reader of a fraction stops at.
type Instant.Stops (ending: List Char): Prop = {
  none: Instant.readFraction ending = Some (0, ending),
  digits: ∀ (worth sum: Nat) => Instant.readFractionDigits worth sum ending = Some (sum, ending)
}

--| Three digits after the point are read as whole milliseconds.
theorem Instant.readThreeDigits ∀ (first second third: Nat) (ending: List Char)
    (small: first ≤ 9 ∧ second ≤ 9 ∧ third ≤ 9)
    (stops: Instant.Stops ending):
    Instant.readFraction (['.', Nat.digitChar first, Nat.digitChar second, Nat.digitChar third] ++ ending)
      = Some (first * 100000 + second * 10000 + third * 1000, ending) :=
  rewrite Char.digitValueChar first small.left,
      Char.digitValueChar second small.right.left,
      Char.digitValueChar third small.right.right,
      stops.digits

--| Six digits after the point are read as microseconds.
theorem Instant.readSixDigits ∀ (a b c d e f: Nat) (ending: List Char)
    (small: a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9 ∧ d ≤ 9 ∧ e ≤ 9 ∧ f ≤ 9)
    (stops: Instant.Stops ending):
    Instant.readFraction
      (['.', Nat.digitChar a, Nat.digitChar b, Nat.digitChar c, Nat.digitChar d, Nat.digitChar e, Nat.digitChar f]
        ++ ending)
      = Some (a * 100000 + b * 10000 + c * 1000 + d * 100 + e * 10 + f * 1, ending) :=
  let (isA, isB, isC, isD, isE, isF) := small
  rewrite Char.digitValueChar a isA,
      Char.digitValueChar b isB,
      Char.digitValueChar c isC,
      Char.digitValueChar d isD,
      Char.digitValueChar e isE,
      Char.digitValueChar f isF,
      stops.digits

--| A fraction's digits are read back as its microseconds.
theorem Instant.readFractionBack ∀ (microsecond: Nat) (ending: List Char)
    (small: microsecond < 1000000)
    (stops: Instant.Stops ending):
    Instant.readFraction (Instant.fractionDigits microsecond ++ ending) = Some (microsecond, ending) :=
  match none: microsecond == 0 with
    | True =>
      let zero: microsecond = 0 := none.read
      rewrite zero then stops.none
    | False =>
      match short: microsecond % 1000 == 0 with
        | True =>
          let sum: microsecond / 1000 / 100 * 100000
            + microsecond / 1000 % 100 / 10 * 10000
            + microsecond / 1000 % 100 % 10 * 1000
            = microsecond :=
            arithmetic [short.read]
          Eq.trans
            (Instant.readThreeDigits
              (microsecond / 1000 / 100)
              (microsecond / 1000 % 100 / 10)
              (microsecond / 1000 % 100 % 10)
              ending
              (arithmetic, arithmetic, arithmetic)
              stops)
            (rewrite sum)
        | False =>
          let sum: microsecond / 100 / 100 / 10 * 100000
            + microsecond / 100 / 100 % 10 * 10000
            + microsecond / 100 % 100 / 10 * 1000
            + microsecond / 100 % 100 % 10 * 100
            + microsecond % 100 / 10 * 10
            + microsecond % 100 % 10 * 1
            = microsecond :=
            arithmetic
          Eq.trans
            (Instant.readSixDigits
              (microsecond / 100 / 100 / 10)
              (microsecond / 100 / 100 % 10)
              (microsecond / 100 % 100 / 10)
              (microsecond / 100 % 100 % 10)
              (microsecond % 100 / 10)
              (microsecond % 100 % 10)
              ending
              (arithmetic, arithmetic, arithmetic, arithmetic, arithmetic, arithmetic)
              stops)
            (rewrite sum)

--| After a moment's day, its time is read back as the moment.
theorem Instant.readTimeBack ∀ (instant: Instant) (ending: List Char)
    (stops: Instant.Stops ending):
    Instant.readTime instant.date
      (['T', ..Date.twoDigits instant.hour]
        ++ [':', ..Date.twoDigits instant.minute]
        ++ [':', ..Date.twoDigits instant.second]
        ++ Instant.fractionDigits instant.microsecond
        ++ ending)
      = Some (instant, ending) :=
  let (inHour, inMinute, inSecond, inMicro) := (Instant.partsAreTime instant).read
  rewrite Date.readTwoDigits instant.hour arithmetic,
      Date.readTwoDigits instant.minute arithmetic,
      Date.readTwoDigits instant.second arithmetic,
      Instant.readFractionBack instant.microsecond ending inMicro stops,
      Instant.ofPartsParts instant

--| A moment's digits and an offset are read as the moment so many minutes
--| before it, if that is in the years 1 to 9999 too: what the laws below
--| say for each offset.
theorem Instant.readEnding ∀ (local: Instant) (ending: List Char) (ahead: Int)
    (stops: Instant.Stops ending)
    (isAhead: Instant.readOffset ending = Some ahead)
    (inRange: local.inTextRange)
    (inRangeInUtc: ({ sinceEpoch = local.sinceEpoch - ahead * 60000000 }: Instant).inTextRange):
    Instant.read (Text.fromList (local.digits ++ ending)) = Some { sinceEpoch = local.sinceEpoch - ahead * 60000000 } :=
  let (a, b, c, d, e, f, g, h, i, j, ten) := Date.textIsTen local.date inRange.read
  let isDate: Date.read (Text.fromList [a, b, c, d, e, f, g, h, i, j]) = Some local.date :=
    rewrite <- ten then Date.readText local.date inRange.read
  rewrite ten, isDate, Instant.readTimeBack local ending stops, isAhead, inRangeInUtc

--| A moment's text is read back as the moment, for the years 1 to 9999, the
--| ones four digits can write.
theorem Instant.readText ∀ (instant: Instant)
    (inRange: 1 ≤ instant.date.year ∧ instant.date.year ≤ 9999):
    Instant.read instant.text = Some instant :=
  let same: instant.sinceEpoch - 0 * 60000000 = instant.sinceEpoch := arithmetic
  let fits: instant.inTextRange := rewrite inRange.left, inRange.right
  Eq.trans
    (Instant.readEnding instant
      ['Z']
      0
      { none = byComputing, digits = (_ _ => byComputing) }
      byComputing
      fits
      (rewrite same then fits))
    (rewrite same)

--| An offset from UTC as RFC 3339 writes one: `+01:00`.
def Instant.offsetDigits (sign: Char) (hours minutes: Nat): List Char :=
  [sign, ..Date.twoDigits hours] ++ [':', ..Date.twoDigits minutes]

--| A moment's digits with `+` and an offset are read as the moment that
--| much earlier: `14:08:01+01:00` is 13:08:01 in UTC.
theorem Instant.readAhead ∀ (local: Instant) (hours minutes: Nat)
    (small: hours < 24 ∧ minutes < 60)
    (inRange: local.inTextRange)
    (inRangeInUtc: (local.minus (Duration.ofSeconds ((hours * 60 + minutes) * 60))).inTextRange):
    Instant.read (Text.fromList (local.digits ++ Instant.offsetDigits '+' hours minutes))
      = Some (local.minus (Duration.ofSeconds ((hours * 60 + minutes) * 60))) :=
  let same: local.sinceEpoch - (hours * 60 + minutes).toInt * 60000000
    = local.sinceEpoch - ((hours * 60 + minutes) * 60 * 1000000).toInt :=
    arithmetic
  let isAhead: Instant.readOffset (Instant.offsetDigits '+' hours minutes) = Some (hours * 60 + minutes).toInt :=
    rewrite Date.readTwoDigits hours arithmetic, Date.readTwoDigits minutes arithmetic, small.left, small.right
  let read :=
    Instant.readEnding local
      (Instant.offsetDigits '+' hours minutes)
      (hours * 60 + minutes).toInt
      { none = byComputing, digits = (_ _ => byComputing) }
      isAhead
      inRange
      (rewrite same then inRangeInUtc)
  Eq.trans read (rewrite same)

--| A moment's digits with `-` and an offset are read as the moment that
--| much later: `14:08:01-05:30` is 19:38:01 in UTC.
theorem Instant.readBehind ∀ (local: Instant) (hours minutes: Nat)
    (small: hours < 24 ∧ minutes < 60)
    (inRange: local.inTextRange)
    (inRangeInUtc: (local.plus (Duration.ofSeconds ((hours * 60 + minutes) * 60))).inTextRange):
    Instant.read (Text.fromList (local.digits ++ Instant.offsetDigits '-' hours minutes))
      = Some (local.plus (Duration.ofSeconds ((hours * 60 + minutes) * 60))) :=
  let same: local.sinceEpoch - -(hours * 60 + minutes).toInt * 60000000
    = local.sinceEpoch + ((hours * 60 + minutes) * 60 * 1000000).toInt :=
    arithmetic
  let isAhead: Instant.readOffset (Instant.offsetDigits '-' hours minutes) = Some (-(hours * 60 + minutes).toInt) :=
    rewrite Date.readTwoDigits hours arithmetic, Date.readTwoDigits minutes arithmetic, small.left, small.right
  let read :=
    Instant.readEnding local
      (Instant.offsetDigits '-' hours minutes)
      (-(hours * 60 + minutes).toInt)
      { none = byComputing, digits = (_ _ => byComputing) }
      isAhead
      inRange
      (rewrite same then inRangeInUtc)
  Eq.trans read (rewrite same)
