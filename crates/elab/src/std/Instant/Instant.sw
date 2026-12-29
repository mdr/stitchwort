--| `Instant`: a moment, such as 14:08:01 on 24 December 2026 in UTC, to the
--| microsecond; and `Duration`, a length of time.
--|
--|   import Std (Date, Duration, Instant)
--|
--|   def placed: Instant := Instant.at (Date.of 2026 12 24) 14 8 1
--|
--|   test "a day to pay" := (placed.plus (Duration.ofDays 1)).text == "2026-12-25T14:08:01Z"
--|
--|   test "the day it was placed" := placed.date == Date.of 2026 12 24
--|
--|   test "the same moment, written in Paris" := Instant.read "2026-12-24T15:08:01+01:00" == Some placed
--|
--| Write a moment you know with [`Instant.at`], which doesn't compile for a
--| time that doesn't exist, such as 24:00. The time now is `Clock.now ()`.
--| Numbers known only when the program runs go through [`Instant.ofParts`],
--| and text through [`Instant.read`]; both give an `Option`. Moments compare
--| with `<`, `==` and the rest, earlier first, and `"${instant}"` is
--| `2026-12-24T14:08:01Z`.
--|
--| Everything is in UTC: `instant.date` is the day it is in UTC then, and
--| `instant.hour` the hour. There are no time zones. Every day has 86,400
--| seconds: leap seconds aren't counted, as computers' clocks don't.
--|
--| What is proved, for every moment before and after 1970
--| (Instant/Laws.sw): a moment's day and time of day make that moment again
--| (`Instant.ofPartsParts`), a moment made from a day and a time of day has
--| that day and time (`Instant.partsOf`), one moment is before another when
--| its microseconds are fewer (`Instant.lessIsMicros`), and, for the years 1
--| to 9999, a moment's text is read back as the moment
--| (`Instant.readText`), written with an offset too (`Instant.readAhead`,
--| `Instant.readBehind`). A text that is read as a moment need not be that
--| moment's own text, as a date's is (`Date.textOfRead`): `14:08:01.5Z`,
--| `14:08:01.500Z` and `15:08:01.500+01:00` name one moment, and
--| `Instant.text` writes the second.
-- docs/proposals/dates-and-times.md §2 and §5.

--| A length of time, never negative: a time limit, or how long something
--| took. Make one with [`Duration.ofSeconds`], [`Duration.ofMinutes`],
--| [`Duration.ofHours`] or [`Duration.ofDays`], or with `ofMillis` or
--| `ofMicros` for less than a second, and read it with `toSeconds` and the
--| like. `instant.plus (Duration.ofMinutes 10)` is ten minutes later.
-- Held in microseconds, as an `Instant` is.
type Duration = { micros: Nat }

--| `micros` microseconds.
def Duration.ofMicros (micros: Nat): Duration := { micros = micros }

--| `millis` milliseconds.
def Duration.ofMillis (millis: Nat): Duration := { micros = millis * 1000 }

--| `seconds` seconds.
def Duration.ofSeconds (seconds: Nat): Duration := { micros = seconds * 1000000 }

--| `minutes` minutes.
def Duration.ofMinutes (minutes: Nat): Duration := { micros = minutes * 60000000 }

--| `hours` hours.
def Duration.ofHours (hours: Nat): Duration := { micros = hours * 3600000000 }

--| `days` days of 24 hours, as every day of an [`Instant`] is.
def Duration.ofDays (days: Nat): Duration := { micros = days * 86400000000 }

--| The length in microseconds.
def Duration.toMicros (duration: Duration): Nat := duration.micros

--| The length in whole milliseconds, rounded down.
def Duration.toMillis (duration: Duration): Nat := duration.micros / 1000

--| The length in whole seconds, rounded down.
def Duration.toSeconds (duration: Duration): Nat := duration.micros / 1000000

--| The length in whole minutes, rounded down.
def Duration.toMinutes (duration: Duration): Nat := duration.micros / 60000000

--| The length in whole hours, rounded down.
def Duration.toHours (duration: Duration): Nat := duration.micros / 3600000000

--| The length in whole days of 24 hours, rounded down.
def Duration.toDays (duration: Duration): Nat := duration.micros / 86400000000

--| How much longer this length is than an `earlier` one, or nothing if it
--| isn't longer: what has passed between two readings of [`Clock.elapsed`],
--| `(Clock.elapsed ()).since start`.
def Duration.since (duration earlier: Duration): Duration := { micros = duration.micros - earlier.micros }

--| A moment, held as how many microseconds it is after the start of 1970 in
--| UTC (negative for the moments before), leap seconds not counted.
-- Microseconds are the resolution of a database's timestamps, which a
-- coarser unit would round. The field isn't hidden: every whole number is a
-- moment, and proofs about moments are arithmetic.
type Instant = { sinceEpoch: Int }

--| The moment `micros` microseconds after the start of 1970, or before it
--| for a negative number.
def Instant.ofMicros (micros: Int): Instant := { sinceEpoch = micros }

--| The moment `millis` milliseconds after the start of 1970.
def Instant.ofMillis (millis: Int): Instant := { sinceEpoch = millis * 1000 }

--| The moment `seconds` seconds after the start of 1970.
def Instant.ofSeconds (seconds: Int): Instant := { sinceEpoch = seconds * 1000000 }

--| Microseconds since the start of 1970, negative before it.
def Instant.toMicros (instant: Instant): Int := instant.sinceEpoch

--| Whole milliseconds since the start of 1970, rounded down: a moment
--| within the last millisecond of 1969 is at -1.
def Instant.toMillis (instant: Instant): Int := instant.sinceEpoch / 1000

--| Whole seconds since the start of 1970, rounded down.
def Instant.toSeconds (instant: Instant): Int := instant.sinceEpoch / 1000000

--| Whether a day has this time: hours 0 to 23, minutes and seconds 0 to 59,
--| and less than a million microseconds.
def Instant.isTime (hour minute second microsecond: Nat): Bool :=
  hour < 24 ∧ minute < 60 ∧ second < 60 ∧ microsecond < 1000000

--| The moment of a day and a time of day in UTC:
--| `Instant.at (Date.of 2026 12 24) 14 8 1`, or with microseconds,
--| `Instant.at (Date.of 2026 12 24) 14 8 1 (microsecond := 500000)`. A time
--| that doesn't exist, such as `24 0 0`, doesn't compile. For numbers the
--| program only has when it runs, use [`Instant.ofParts`].
def Instant.at (date: Date) (hour minute second: Nat) (microsecond: Nat := 0)
    [auto real: Instant.isTime hour minute second microsecond = True]:
    Instant :=
  { sinceEpoch = date.days * 86400000000 + (((hour * 60 + minute) * 60 + second) * 1000000 + microsecond).toInt }

--| The moment of a day and a time of day in UTC, or `None` if no day has
--| that time: `Instant.ofParts date 24 0 0 0` is `None`.
def Instant.ofParts (date: Date) (hour minute second microsecond: Nat): Option Instant :=
  if Instant.isTime hour minute second microsecond then
    Some (Instant.at date hour minute second (microsecond := microsecond))
  else None

--| The day it is at this moment, in UTC.
def Instant.date (instant: Instant): Date := { days = instant.sinceEpoch / 86400000000 }

--| Microseconds since the day began, in UTC.
def Instant.sinceMidnight (instant: Instant): Nat := instant.sinceEpoch.modNat 86400000000

--| The hour of the day in UTC, 0 to 23.
-- Divided one unit at a time, here and below, which `arithmetic` can follow.
def Instant.hour (instant: Instant): Nat := instant.sinceMidnight / 1000000 / 60 / 60

--| The minute of the hour, 0 to 59.
def Instant.minute (instant: Instant): Nat := instant.sinceMidnight / 1000000 / 60 % 60

--| The second of the minute, 0 to 59.
def Instant.second (instant: Instant): Nat := instant.sinceMidnight / 1000000 % 60

--| The microsecond of the second, 0 to 999,999.
def Instant.microsecond (instant: Instant): Nat := instant.sinceMidnight % 1000000

--| The moment `length` later.
def Instant.plus (instant: Instant) (length: Duration): Instant :=
  { sinceEpoch = instant.sinceEpoch + length.micros.toInt }

--| The moment `length` earlier.
def Instant.minus (instant: Instant) (length: Duration): Instant :=
  { sinceEpoch = instant.sinceEpoch - length.micros.toInt }

--| How long after `earlier` this moment is: `now.since started`. Nothing if
--| `earlier` is really later, since a `Duration` is never negative.
def Instant.since (instant earlier: Instant): Duration := { micros = (instant.sinceEpoch - earlier.sinceEpoch).toNat }

--| Whether the moment has a text that [`Instant.read`] reads: its day in UTC
--| is in the years 1 to 9999, which four digits can write.
def Instant.inTextRange (instant: Instant): Bool :=
  let year := instant.date.year
  1 ≤ year ∧ year ≤ 9999

--| Microseconds as they follow the seconds of a moment's text: nothing for
--| none, three digits if they are whole milliseconds (`.500`), and six
--| otherwise (`.000250`).
def Instant.fractionDigits (microsecond: Nat): List Char :=
  if microsecond == 0 then []
  else if microsecond % 1000 == 0 then
    ['.', Nat.digitChar (microsecond / 1000 / 100), ..Date.twoDigits (microsecond / 1000 % 100)]
  else
    ['.', ..Date.twoDigits (microsecond / 100 / 100)]
      ++ Date.twoDigits (microsecond / 100 % 100)
      ++ Date.twoDigits (microsecond % 100)

--| The day and time in UTC as a moment's text has them, before the `Z`:
--| `2026-12-24T14:08:01.500`.
def Instant.digits (instant: Instant): List Char :=
  instant.date.text.toList
    ++ ['T', ..Date.twoDigits instant.hour]
    ++ [':', ..Date.twoDigits instant.minute]
    ++ [':', ..Date.twoDigits instant.second]
    ++ Instant.fractionDigits instant.microsecond

--| The moment as RFC 3339 writes it, in UTC: `2026-12-24T14:08:01Z`. A
--| fraction of the second is there only if there is one, in three digits or
--| six, the fewer that are exact: `2026-12-24T14:08:01.500Z`. RFC 3339 has
--| four digits for the year; a moment outside the years 0 to 9999 is
--| written with the year as [`Date.text`] writes it, which other programs
--| won't read.
def Instant.text (instant: Instant): Text := Text.fromList (instant.digits ++ ['Z'])

--| The digits of a fraction, from the one worth `worth` microseconds on,
--| added to `sum`, and what follows them. `None` if a digit worth less than
--| a microsecond isn't 0.
def Instant.readFractionDigits (worth sum: Nat): (chars: List Char) → Option (Nat, List Char)
  | [] => Some (sum, [])
  | [char, ..rest] =>
    match Char.digitValue char with
      | Some digit =>
        if worth == 0 ∧ digit ≠ 0 then None else Instant.readFractionDigits (worth / 10) (sum + digit * worth) rest
      | None => Some (sum, [char, ..rest])

--| The microseconds that follow the seconds in a moment's text, 0 if there
--| is no `.`, and what comes after them.
def Instant.readFraction: (chars: List Char) → Option (Nat, List Char)
  | ['.', first, ..rest] =>
    if (Char.digitValue first).isSome then Instant.readFractionDigits (worth := 100000) (sum := 0) [first, ..rest]
    else None
  | ['.'] => None
  | chars => Some (0, chars)

--| The minutes an offset at the end of a text is ahead of UTC: 0 for `Z`,
--| 60 for `+01:00`, -330 for `-05:30`. Hours go to 23 and minutes to 59.
def Instant.readOffset: (chars: List Char) → Option Int
  | ['Z'] => Some 0
  | [sign, a, b, ':', c, d] =>
    match (Text.readDigits 0 [a, b], Text.readDigits 0 [c, d]) with
      | (Some hours, Some minutes) =>
        if hours < 24 ∧ minutes < 60 then
          sign
            |> match some
              | '+' => (hours * 60 + minutes).toInt
              | '-' => -(hours * 60 + minutes).toInt
        else None
      | _ => None
  | _ => None

--| The time of day after a day's text, `T14:08:01.500`, as a moment on
--| `date`, and what comes after it.
def Instant.readTime (date: Date) (chars: List Char): Option (Instant, List Char) :=
  let ['T', a, b, ':', c, d, ':', e, f, ..rest] := chars else None
  match (Text.readDigits 0 [a, b], Text.readDigits 0 [c, d], Text.readDigits 0 [e, f], Instant.readFraction rest) with
    | (Some hour, Some minute, Some second, Some (microsecond, ending)) =>
      (Instant.ofParts date hour minute second microsecond).map (instant => (instant, ending))
    | _ => None

--| The moment a text such as `2026-12-24T14:08:01Z` names, or `None`. The
--| text is RFC 3339's: a day, `T`, a time with seconds, and `Z` or how far
--| the time is ahead of UTC. `2026-12-24T15:08:01+01:00` is the same moment
--| as `2026-12-24T14:08:01Z`; the offset itself isn't kept. `-00:00` is
--| read as `Z`.
--|
--| It is read strictly. These are `None`:
--|
--| - no offset at all (`2026-12-24T14:08:01`): a clock on some wall, which
--|   isn't a moment until you know where; and a day alone;
--| - a day or a time that doesn't exist: `2026-02-30`, `24:00:00`, and the
--|   leap second `23:59:60`, which an `Instant` has no place for;
--| - an offset over 23 hours or 59 minutes, or written another way (`+01`,
--|   `+0100`);
--| - a part of a microsecond: digits after the sixth of a fraction have to
--|   be 0, and `.` needs a digit after it;
--| - a small `t` or `z`, a space for the `T`, a zone's name after the
--|   offset (`[Europe/Paris]`), or anything else before or after;
--| - a year other than 0001 to 9999, as written or in UTC.
def Instant.read (text: Text): Option Instant :=
  let [a, b, c, d, e, f, g, h, i, j, ..time] := text.toList else None
  (Date.read (Text.fromList [a, b, c, d, e, f, g, h, i, j])).flatMap (date =>
    (Instant.readTime date time).flatMap ((local, ending) =>
      (Instant.readOffset ending).flatMap (ahead =>
        let instant: Instant := { sinceEpoch = local.sinceEpoch - ahead * 60000000 }
        if instant.inTextRange then Some instant else None)))

--| A moment shows as its text, `2026-12-24T14:08:01Z`, and not as the number
--| it is held as, which nobody can read.
instance Instant.instShow: Show Instant := Show.fromText Instant.text

test "Instant: the same moment in three units" :=
  Instant.ofSeconds 2 == Instant.ofMillis 2000 ∧ Instant.ofMillis 2000 == Instant.ofMicros 2000000

test "Instant: coarser readings round down, before 1970 too" :=
  [1999999, -1].map Instant.ofMicros |> .map (instant => (instant.toSeconds, instant.toMillis, instant.toMicros))
    == [(1, 1999, 1999999), (-1, -1, -1)]

test "Duration: the same length in three units, and coarser readings round down" :=
  Duration.ofSeconds 2 == Duration.ofMillis 2000
    ∧ Duration.ofMillis 2000 == Duration.ofMicros 2000000
    ∧ ((Duration.ofMicros 1999999).toSeconds, (Duration.ofMicros 1999999).toMillis) == (1, 1999)

test "Duration: minutes, hours and days are so many seconds, and are read rounded down" :=
  Duration.ofMinutes 2 == Duration.ofSeconds 120
    ∧ Duration.ofHours 2 == Duration.ofMinutes 120
    ∧ Duration.ofDays 2 == Duration.ofHours 48
    ∧ [Duration.ofSeconds 172799, Duration.ofDays 2].map (length => (length.toDays, length.toHours, length.toMinutes))
      == [(1, 47, 2879), (2, 48, 2880)]

test "Instant.at: the start of 1970, and the microsecond before it" :=
  Instant.at (Date.of 1970 1 1) 0 0 0 == Instant.ofMicros 0
    ∧ Instant.at (Date.of 1969 12 31) 23 59 59 (microsecond := 999999) == Instant.ofMicros (-1)

test "Instant.ofParts: only times that a day has" :=
  [(0, 0, 0, 0), (23, 59, 59, 999999), (24, 0, 0, 0), (0, 60, 0, 0), (23, 59, 60, 0), (0, 0, 0, 1000000)].map
    ((hour, minute, second, microsecond) =>
      (Instant.ofParts (Date.of 2026 12 24) hour minute second microsecond).isSome)
    == [True, True, False, False, False, False]

test "Instant: the day and time of day, before 1970 and after" :=
  [Instant.ofMicros (-1), Instant.ofMicros 1798121281000250].map (instant =>
    (instant.date, instant.hour, instant.minute, instant.second, instant.microsecond))
    == [(Date.of 1969 12 31, 23, 59, 59, 999999), (Date.of 2026 12 24, 14, 8, 1, 250)]

test "Instant.plus, minus and since" :=
  let noon := Instant.at (Date.of 1970 1 1) 12 0 0
  let day := Duration.ofSeconds 86400
  (noon.minus day == Instant.at (Date.of 1969 12 31) 12 0 0)
    ∧ (noon.minus day).plus day == noon
    ∧ noon.since (noon.minus day) == day
    ∧ (noon.minus day).since noon == Duration.ofMicros 0

test "Instant: earlier moments are less" :=
  Instant.ofMicros (-1) < Instant.ofMicros 0
    ∧ [Instant.ofSeconds 5, Instant.ofSeconds (-5), Instant.ofSeconds 0].sort
      == [Instant.ofSeconds (-5), Instant.ofSeconds 0, Instant.ofSeconds 5]

--| Moments and their texts, for the tests.
def Instant.Tests.texts: List (Instant, Text) :=
  let day := Date.of 2026 12 24
  [
    (Instant.at day 14 8 1, "2026-12-24T14:08:01Z"),
    (Instant.at day 14 8 1 (microsecond := 500000), "2026-12-24T14:08:01.500Z"),
    (Instant.at day 14 8 1 (microsecond := 7000), "2026-12-24T14:08:01.007Z"),
    (Instant.at day 14 8 1 (microsecond := 250), "2026-12-24T14:08:01.000250Z"),
    (Instant.at day 14 8 1 (microsecond := 123456), "2026-12-24T14:08:01.123456Z"),
    (Instant.ofMicros (-1), "1969-12-31T23:59:59.999999Z"),
    (Instant.at (Date.of 1 1 1) 0 0 0, "0001-01-01T00:00:00Z"),
    (Instant.at (Date.of 9999 12 31) 23 59 59 (microsecond := 999999), "9999-12-31T23:59:59.999999Z")
  ]

test "Instant.text: as short as is exact, and shown so" :=
  Instant.Tests.texts.map (.fst.text) == Instant.Tests.texts.map (.snd)
    ∧ "${Instant.ofSeconds 0}" == "1970-01-01T00:00:00Z"

test "Instant.read: what Instant.text writes" :=
  Instant.Tests.texts.map (.snd) |> .map Instant.read == Instant.Tests.texts.map (.fst) |> .map Some

test "Instant.read: fractions of other lengths" :=
  ["14:08:01.5Z", "14:08:01.50Z", "14:08:01.500000000Z", "14:08:01.0Z", "14:08:01.12Z"].map (time =>
    (Instant.read "2026-12-24T${time}").map (.microsecond))
    == [Some 500000, Some 500000, Some 500000, Some 0, Some 120000]

test "Instant.read: an offset either side of UTC names the same moment" :=
  ["2026-12-24T15:08:01+01:00", "2026-12-24T08:38:01-05:30", "2026-12-24T14:08:01-00:00",
        "2026-12-24T14:08:01+00:00"].map Instant.read
    == List.replicate 4 (Some (Instant.at (Date.of 2026 12 24) 14 8 1))

test "Instant.read: an offset that crosses midnight, the year or 1970" :=
  ["2026-12-25T00:30:00+01:00", "2027-01-01T00:30:00+01:00", "2026-12-31T23:30:00-01:00",
    "1970-01-01T00:00:00+23:59"].map
    (text => (Instant.read text).map (.text))
    == [
      Some "2026-12-24T23:30:00Z",
      Some "2026-12-31T23:30:00Z",
      Some "2027-01-01T00:30:00Z",
      Some "1969-12-31T00:01:00Z"
    ]

test "Instant.read: an offset that is out of range or written another way" :=
  ["+24:00", "-24:00", "+01:60", "-00:60", "+01", "+0100", "+1:00", "01:00", " 01:00", "+01:00Z", "Z+01:00",
    "+01:0x"].map
    (offset => Instant.read "2026-12-24T14:08:01${offset}")
    == List.replicate 12 None

test "Instant.read: an offset can't take the moment outside the years 1 to 9999" :=
  ["0001-01-01T00:30:00+01:00", "9999-12-31T23:30:00-01:00"].map Instant.read == [None, None]

test "Instant.read: nothing else" :=
  let refused := ["", "2026-12-24", "2026-12-24T14:08:01", "2026-12-24T14:08Z", "2026-12-24t14:08:01Z",
    "2026-12-24T14:08:01z", "2026-12-24 14:08:01Z", "2026-12-24T14:08:01.Z", "2026-12-24T14:08:01.",
    "2026-12-24T14:08:01,5Z", "2026-12-24T14:08:01.1234567Z", "2026-12-24T23:59:60Z", "2026-12-24T24:00:00Z",
    "2026-12-24T14:60:00Z", "2026-13-01T00:00:00Z", "2026-02-30T00:00:00Z", "0000-01-01T00:00:00Z",
    "10000-01-01T00:00:00Z", "2026-12-24T14:08:01Z[Europe/Paris]", "2026-12-24T14:08:01Z ", " 2026-12-24T14:08:01Z",
    "1798121281"]
  refused.filter (text => (Instant.read text).isSome) == []

test "Duration.since: what passed between two readings, never less than nothing" :=
  (Duration.ofMillis 12).since (Duration.ofMillis 5) == Duration.ofMillis 7
    ∧ (Duration.ofMillis 5).since (Duration.ofMillis 12) == Duration.ofMillis 0
