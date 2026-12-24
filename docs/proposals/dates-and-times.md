# Dates and times

**Status:** a paper with probes (SW-8135, 24 December 2026, Fable). Nothing in the library or the compiler is changed.
It answers obstacle 3 of [the newcomer's trial](../reviews/database-newcomer-trial.md): a race-timing service could
neither read nor show a time.

Labels: **[run]** checked today with the compiler of batch 46; the files are in [dates-and-times/](dates-and-times/).
**[read]** from this repository. **[looked up]** fetched today from the page cited. **[source]** from PostgreSQL's
source, not its manual. **[guess]** nothing behind it.

Taken as decided: D4201 (every database operation has a meaning proofs can use), D4170 and D4176 (only marked types
convert to JSON; a bare `Nat` or `Int` is refused), D4168 (no native code but Stitchwort's), D4166 (`Clock` is an
ability). Everything else here is this paper's proposal.

## 0. The page that stands alone

**The problem.** A column can hold text, whole numbers and truth values. The race service's `crossed timestamptz` is
left out of its schema file, so the service can record a finish only by letting the database fill the time in, and can
never show it. The library has a moment (`Instant`) and nothing that writes it as text, reads it, stores it, or knows
what day it falls on.

**The change.** Two types travel, each one way only:

| Type | What it is | In PostgreSQL | In JSON |
|---|---|---|---|
| `Instant` (exists) | a moment, to the microsecond | `timestamptz` | `"2026-12-24T14:08:01.500Z"` (RFC 3339) |
| `Date` (new) | a day of the calendar, no time and no place | `date` | `"2026-12-24"` |

Both cover the years 0001 to 9999, the ones RFC 3339 can write in four digits. The service works in UTC; there are no
time zones in the first version. A time of day, a date with a time and no zone (`timestamp`), `interval` and zones
come later (§2, §3).

**What it should do.** The race service after the change **[guess: none of this is built]**. Its migration's column
loses the default, `crossed timestamptz not null`, and then:

```
type Finish = { runner: Nat, seconds: Nat, crossed: Instant }

@[json]
type Placed = { @[json.digits] bib: Nat, name: Text, @[json.digits] seconds: Nat, crossed: Instant }

def finished (id: Nat) (arrival: Arrival): {Sql Event, Clock, Fail, Throw ApiError} Response :=
  let crossed := Clock.now ()
  Sql.transaction (() =>
    match (runnerById id).first.fetch with
      | None => noSuchRunner
      | Some runner =>
        if runner.withdrawn then Http.refuse Status.conflict "withdrawn" "that runner has withdrawn"
        else
          match (record id arrival.seconds.toNat crossed).save with
            | Ok _ => Http.noContent
            | Err _ => Http.refuse Status.conflict "already_finished" "that runner has finished already")

test "a finish is shown with the time it was recorded" :=
  Clock.fixed (Instant.at (Date.of 2026 12 24) 14 8 1) (() => …) == "…\"crossed\":\"2026-12-24T14:08:01Z\"…"
```

`GET /results` answers `{"bib":17,"name":"Ada","seconds":1512,"crossed":"2026-12-24T14:08:01Z"}`. The time comes from
the service's `Clock`, so a test fixes it and a theorem can speak of it (§4.4). Nothing in the handler mentions a
format or a zone. The laws are in §2.3, the checker's cost in §2.4, the questions for Matt in §8.

## 1. What exists

All **[read]**.

- **`Clock/Clock.sw`.** `type Instant = { sinceEpoch: Nat }`, microseconds since the start of 1970, leap seconds not
  counted; `Duration = { micros: Nat }`; the ability's `now`, `elapsed` and `pause`, with handlers `real`, `fixed` and
  `ticking` and three laws about the last two. An `Instant` can't be before 1970 and has no text and no calendar.
- **`Http/Http.sw`.** `Http.Date.civil (days: Nat): (Nat, Nat, Nat)`, the calendar from a day number, written for the
  `date` header, with four test values and no theorem. Http reads no date. This is the library's only calendar.
- **`Sql/Sql.sw`.** A value on the wire is a `Sql.Value`: `Null`, `Words`, `Whole`, `Flag`. `Sql.Kind` is `TextKind |
  IntegerKind | BooleanKind`, each with its SQL name and the type numbers it reads. A column's type has a `Sql.Plain`
  instance: `write`, the `text` the server sends back, `read`, `fits` (can the database hold it), and the laws
  `sentAs` and `back` (read what was written, get the value). `Sql.Ranked` gives a place in an order both sides agree
  on, as a list of numbers. A value that doesn't fit is the clash `CantHold`; a cell that can't be read is a
  `Sql.Wrong`, which never holds the value.
- **The driver.** Values go as text, "with its type left to the server", and come back as text. Every session starts
  with `DateStyle = ISO` and `TimeZone = UTC` (`Postgres/Wire.sw`), so the text of a time is already fixed. The
  settings the server reports at sign-in are kept (`Postgres/Exchange.sw`); nothing checks these two.
- **The checks.** `Sql.Migrate.kindOf` maps a type number to a kind, and any other column is left out of the schema
  file with "a type the library has no kind for"; `Sql.verify` compares the live catalogue with the schema on every
  connection. The agreement tests (`docs/reviews/postgres-conformance`) compare generated statements' answers on
  PostgreSQL 18.7 with the model's, 718 a seed.
- **JSON.** `Json.Codec` instances for text, booleans, `SafeNat`, `SafeInt`, lists, options and maps; `@[json]` marks
  a program's type. `Json.Codec.via to from` makes a codec from another; its doc's example is "a timestamp is its text
  in JSON". OpenAPI writes text as `{"type":"string"}`, with no place for a format.
- **Said before.** `microservices.md`: "instants and durations as new types, calendar dates later" and "bind or
  postpone zones". Chapter 14 of the guide: "No dates or times". No ticket but this one.

## 2. The types

### 2.1 First

**`Instant`**, as now but able to go below zero (D-b): a whole number of microseconds from the start of 1970 UTC, leap
seconds not counted. A microsecond is PostgreSQL's resolution, so nothing is rounded on the way in or out.

**`Date`**: a day in the Gregorian calendar, run backwards before 1582 (PostgreSQL's too, as far as I know: §4.1). It
is held as one number, days from 1 January 1970, not as year, month and day:

- order, equality, `addDays` and `daysUntil` are then the number's own, with nothing to prove;
- `instant.date` is one division, `Date.ofDays (micros / 86400000000)` (`Int`'s division rounds down, so the last
  microsecond of 1969 is on 31 December **[run]**);
- year, month and day are computed when asked for (`date.year`, `date.month`, `date.day`, `date.weekday`), by the
  function Http already has.

`Date.of 2026 12 24` takes the three numbers and an automatic proof that the day exists, so `Date.of 2026 2 30`
doesn't compile **[run: `valid … = True` as an `auto` argument, `dates.sw.txt`]**. `Date.ofCivil` is the same for
numbers known only at run time, and gives an `Option`.

**Range.** Both types can hold any number, and both *travel* only from 0001-01-01 to 9999-12-31: `fits` is false
outside, JSON refuses to write or read outside, and a database value outside is not read. That is what RFC 3339 can
say ("between 0000AD and 9999AD", four digits **[looked up]**), less year 0, which PostgreSQL prints as `0001-… BC`
**[source]**. PostgreSQL itself holds 4713 BC to 294276 AD for timestamps and to 5874897 AD for dates **[looked up]**,
so every value we send fits.

**`Duration`** stays as it is, never negative, for `pause`, limits and `later.since earlier`. It is not a column:
"bigint, in microseconds" is a unit a schema can't show, and the race's `seconds bigint` is the honest column for a
length of time.

### 2.2 Later, and why

| Left out | Why it can wait | What it needs |
|---|---|---|
| A time of day (`time`) | opening hours, schedules: rarer than the two above | a small type; no zone |
| A date with a time and no zone (`timestamp`) | it is "what the wall clock said", and means a moment only with a zone; reading it as UTC would be a guess | the type, and zones to be useful |
| `interval`, and a length in months and days | three numbers (months, days, microseconds) whose comparison takes a month as 30 days **[source]**; "add a month" needs rules for the 31st | its own design |
| Time zones | §3 | a zone database |
| `infinity` | a column that uses it wants a type that says so, as `Option` says null | `Sql.Ended Instant`, say |
| HTTP dates read (`If-Modified-Since`) | Http only writes its `date` today | three formats to accept (RFC 9110 §5.6.7 **[looked up]**) |

### 2.3 What is proved

| Law | Statement | How |
|---|---|---|
| The calendar undoes itself | `Date.ofCivil date.civil = Some date`, and for a real day `(Date.of y m d).civil = (y, m, d)` | below |
| A real day is what `valid` says | months 1 to 12, days 1 to the month's length, February 29 in years divisible by 4 and not by 100, or by 400 | the definition; the law above is what gives it weight |
| Text is read back | `Date.read date.text = Ok date` and `Instant.read instant.text = Ok instant`, for values in range | from the calendar law and `Text.toNat`'s |
| The database gives back what it was sent | `Sql.Plain`'s `sentAs` and `back`, which the interface already demands | as above, for the server's form (§4.2) |
| The order is the column's | `Sql.Ranked`: the place of an `Instant` is its microseconds, of a `Date` its days | by definition; the claim about the server is trusted and tested (§4.3) |
| Days add | `(date.addDays n).days = date.days + n`; the day after 28 February 2024 is the 29th | the first by definition, the second by computing **[run]** |
| The day of a moment | `(Instant.at date h m s).date = date` | arithmetic |

**The calendar law is the one hard proof.** `arithmetic` can't do it: it fails on the step "the year of day `yoe * 365
+ yoe / 4 - yoe / 100 + doy` is `yoe`", and even on `(y + 400) % 4 = y % 4` **[run: `reading.sw.txt`, its last two
theorems, which fail on purpose]**. What works: the calendar repeats every 146,097 days, so check all of one period by
computing and lift it to every day by one lemma about adding a period. The check of a whole period took **60.2 million
steps, about 10 s**, once, and is cached **[run: `era.sw.txt`, on a loaded machine]**. A proof by cases over the 400
years would check faster and take longer to write.

**As built** (SW-8143, `std/Date/Laws.sw`): by the shape of a period, with each quotient (century, four-year cycle,
year, month) divided out in turn, so that `arithmetic` settles each step. The calendar both ways, the text law and the
rest take 7.0 million steps, about 1 s. `Date.read` gives an `Option`, as `Text.toNat` does, and `Date.ofCivil` takes
the three numbers one by one, so the law reads `Date.ofCivil date.year date.month date.day = Some date`.

**As built** (SW-8144, `std/Instant/`): `Instant` and `Duration` left `Clock/Clock.sw` for a file of their own, which
Clock uses. D-b's `Int` is in. The laws are `Instant.ofPartsParts` (day and time of day make the moment again),
`Instant.partsOf` (the other way), `Instant.lessIsMicros`, `Instant.readText`, and two more, `Instant.readAhead` and
`Instant.readBehind`: the same digits with an offset name the moment that much earlier or later. The year as written
has to be 1 to 9999 too, so `0000-12-31T23:30:00-01:00` is refused although it is a moment of year 1 in UTC.

### 2.4 What a closed date costs the checker [run]

Steps for one declaration, from `check --timings`; `1 + 1 = 2` by computing is 732, so that much is overhead.

| Declaration | Steps | Time |
|---|---|---|
| `def eve: Date := Date.of 2026 12 24` (with its proof that the day exists) | 2,242 | 0.3 ms |
| `(Date.of 2026 12 24).days = 740279` | 3,364 | 0.3 ms |
| its year, month and day are `(2026, 12, 24)` | 4,013 | 0.3 ms |
| its text is `"2026-12-24"` | 5,906 | 0.4 ms |
| one closed date is before another (`byDecision`) | 9,148 | 0.7 ms |
| the day of a closed moment (`Int` division) | 727 | under 0.1 ms |
| *reading* the text `"2026-12-24"` in a theorem | 40,883 | 1.9 ms |

So a date written as numbers is cheap, and one written as text and read by the checker costs ten times more: the
literal is `Date.of 2026 12 24`, and `Instant.at (Date.of 2026 12 24) 14 8 1` for a moment. (The probe counts days
from year 0, not 1970; the arithmetic is the same.)

## 3. Time zones

**With UTC alone** a service can record when something happened, compare, sort and count by moments, add lengths of
time, group by UTC day, and send moments to clients that show them in the reader's zone (browsers carry the zone
database). It reads an offset in JSON (`…+01:00`), which names a moment exactly (§5). **It can't** say what local day
or hour a moment falls in ("finishers before noon in Lisbon"), turn "9 o'clock every morning in London" into moments,
or keep a future appointment right when a country changes its rules.

**What a zone database brings.** The IANA database (RFC 6557): `tzdata2026f.tar.gz` is 472K, and Go's embedded copy
adds "about 450 KB" to a program. Releases come "every few months" with no schedule: two in 2024, three in 2025, six
so far in 2026 **[looked up: data.iana.org/time-zones/releases, pkg.go.dev/time/tzdata]**. Libraries read the
machine's copy (jiff by default, because it "is frequently updated") or carry one (Haskell's `tzdata`) **[looked
up]**. With no native code (D4168), either is Stitchwort code reading a file's bytes into a `Zone` value, the moments
at which an offset changes; a proof could say nothing of its contents. PostgreSQL has its own copy, so `at time zone
'Europe/Lisbon'` in a query means what the server's release says, and the model could agree only by reading the same
data.

**Recommendation: no zones in the first version**, only UTC and fixed offsets on reading. It is the shape java.time
recommends ("many applications can be written only using LocalDate, LocalTime and Instant, with the time-zone added at
the user interface layer" **[looked up]**), and nothing has to change when zones come: they add types (`Zone`, a
moment seen in a zone) and leave `Instant` and `Date` as they are.

## 4. PostgreSQL

### 4.1 What the server holds [looked up: postgresql.org/docs/current/datatype-datetime.html, unless marked]

- `timestamptz` is 8 bytes, a count of microseconds, always UTC: "the originally stated or assumed time zone is not
  retained". Text without an offset is taken to be in the session's `TimeZone`, and output is "always converted from
  UTC to the current timezone zone".
- `timestamp` is the same count with no zone meant; `date` is 4 bytes, a count of days; `interval` is "three integral
  fields: months, days, and microseconds".
- `infinity` and `-infinity` are values of `date`, `timestamp` and, since 17, `interval`.
- With `DateStyle` ISO a moment prints as `1997-12-17 07:37:16-08`: a space, not a `T`, and the offset as hours.
  Fractions print with trailing zeros dropped and are left out when zero; a year before 1 prints with ` BC`; a year
  past 9999 prints wider **[source: `datetime.c`]**.
- Type numbers: `date` 1082, `timestamp` 1114, `timestamptz` 1184, `interval` 1186 **[source: `pg_type.dat`]**.
- A leap second: the parser takes seconds up to 60, and `'23:59:60'::time` becomes `24:00:00` **[source: regression
  tests]**. We never send one.
- Not looked up today: that the calendar is the Gregorian one run backwards, and that `infinity` sorts after every
  value. The agreement tests (§7, step 5) settle the first at the edges.

### 4.2 How values travel

Two new cases of `Sql.Value` and two kinds, so that the model, the generator and the schema check know them:
`InstantKind` (`timestamptz`, reading type number 1184 only) and `DateKind` (`date`, 1082). A `timestamp` column is
**not** read as an `Instant`.

- **Sent**: an `Instant` as `2026-12-24 14:08:01.5+00`, a `Date` as `2026-12-24`: exactly the text the server prints,
  so one function is both `write` and `text` and the law `sentAs` is by computing. The offset is always written, so
  the session's `TimeZone` is never consulted on the way in. Where the statement gives the server nothing to infer the
  type from, the library writes the cast (`$1::timestamptz`).
- **Read**: only that form: four-digit year, a space, an optional fraction of one to six digits, and `+00`. Anything
  else is `Unreadable`: `infinity`, a ` BC`, a five-digit year, another offset. So a session whose `TimeZone` was
  changed gives refusals, never moments an hour out.
- **Checked on connecting**: the check that today asks for `serializable` also wants `TimeZone` to be `UTC` and
  `DateStyle` to start `ISO`, from the settings the server reports at sign-in or by asking.
- **`fits`**: within years 0001 to 9999; outside is `CantHold`, before anything is sent.

### 4.3 The model and the server agreeing

- **Equality and order.** The server compares two `timestamptz` as two 64-bit counts of microseconds, and two dates as
  counts of days. The model compares the same numbers. Nothing is rounded, since both sides keep microseconds. A null
  sorts last, as `Sql.Ranked.option` has it.
- **Grouping by day.** `timestamptz::date` and `date_trunc('day', …)` use the session's zone ("truncation is done with
  respect to the current TimeZone setting" **[looked up]**). The library writes `("crossed" at time zone
  'UTC')::date`, which doesn't, and gives it the meaning `instant.date`. This is `Sql.dayOf`, usable in `where`,
  `orderBy` and `groupBy`.
- **Least and greatest.** `Sql.Numeric` totals answer `Option Int` today; `least` and `greatest` of a moment or a date
  need the answer in the column's own type. Moments get no sum.
- **`infinity` and years outside the range** are in the server and not in the model. The library can't write them; a
  row holding one, written by another program, is a row that isn't read, reported as a row of the wrong kind is now.

### 4.4 `now()` or the service's `Clock`

**The handler reads `Clock.now ()` and sends the value.** Then the write's meaning holds the time (D4201 asks that
every operation have one), a test sets it with `Clock.fixed`, and a theorem can say "the recorded time is the
request's". `now()` in SQL has no value in the model: it is "the start of the current transaction" **[looked up]**,
known only to the server. Read the clock **before** `Sql.transaction`, as in §0: a serializable transaction may run
its body again, and the time of the request should not move when it does.

What the database's clock is better at: with several copies of a service, one clock orders their writes. A column the
database fills (`default now()`) is like a key it numbers, which the library has (`Sql.Add`: the value comes back from
the insert); its meaning would be "some moment the model doesn't choose". Later; until then a table that declares such
a column must write it.

**As built** (SW-8146, on a provisional yes to D4216): the values are `Moment` and `Day`, and the text and its law are in
`std/Sql/Times.sw`. `Sql.Plain`'s `back` is about every value, and the text of a year outside 1 to 9999 isn't read, so
such a value is written `outside 1-9999` and its number. A query or a write of the library's never sends that, since the
value doesn't fit; a statement written by hand (`Sql.Written`) isn't asked whether its values fit, and there PostgreSQL
refuses the text. No statement needed a cast: every value stands beside its column. The settings are asked for
on every connection (`show timezone`, `show datestyle`), beside `transaction_isolation`, not taken from what the server
reported at sign-in. A `date` that refers to a `timestamptz`, which PostgreSQL allows, is refused by `Sql.link`: no value
of the one kind equals one of the other in the model. A schema file imports only the kinds it uses.

**As built** (SW-8147): the generator found no difference (seeds 1, 2 and 77). Its first form also found none when the
model was made, on purpose, to order moments by the millisecond, so it now asks about the microsecond, and the day,
either side of what is stored; the same fault then gave 102 differences in each database.

**As built** (SW-8148): `Sql.dayOf (.crossed)` is a `Sql.Expr`, so it goes where a column's does: `groupBy`, an order, a
choice, a total. For a condition it is `(Sql.dayOf (.crossed)).passes (Sql.is day)`, given to `whereThat`, since `where`
takes a field; `Sql.dayOfIsRange` proves that this is the range of moments from midnight to midnight, which an index on
the column serves. In an answer the day is called `day in UTC`: under the moment's own name, `order by` the moment would
have meant the day. `least`, `greatest` and `having` work on whatever has a `Sql.Extremal`, which says the type they answer
in, so a number's are still an `Int` and moments have no sum. The generator found no difference (seeds 1, 2 and 77); a model that
gave the last microsecond of a day to the next one was noticed, and so was SQL that took the session's day, but the second
only by the cases that run in another time zone.

**As built** (SW-8149): in the guide it is the workshop's second migration that has a time, when a job was `taken` on,
since the first service's `respond` is what the chapter's theorems are about. The race service records `crossed` from
`Clock`, and its theorems are for every time, a mixture's requests each coming with its own.

## 5. JSON and text

**Written.** An `Instant`: `2026-12-24T14:08:01Z`, always `Z`, with a fraction of three or six digits only when needed
(`.500`, `.000250`), the shorter of the two that is exact. A `Date`: `2026-12-24`.

**Read**, strictly (the grammar is RFC 3339's, `full-date "T" full-time` **[looked up: rfc-editor.org/rfc/rfc3339]**):

| Input | RFC 3339 | Here | Why |
|---|---|---|---|
| `…T14:08:01Z` | yes | read | |
| `…T15:08:01+01:00` | yes | read, as the same moment | an offset names the moment exactly; the offset itself is not kept, as `timestamptz` doesn't keep it |
| `…T14:08:01-00:00` | "UTC, local offset unknown" | read as `Z` | RFC 9557 gives `Z` that same meaning **[looked up]** |
| no offset at all | not RFC 3339 | refused | it is a wall-clock time, not a moment; jiff refuses it too |
| `t` and `z` in lower case | "may" be accepted | refused | one spelling |
| a space for the `T` | applications "may" | refused | |
| `.5`, `.123456` | yes, any number of digits | read | |
| `.1234567` and longer | yes | read if every digit past the sixth is 0, else refused | dropping digits would be rounding; Java and Go clients send nine |
| `23:59:60` | allowed "based on leap second rules" | refused | an `Instant` has no such second; Go refuses, jiff reads it as `:59` |
| `24:00:00`, month 13, 30 February, a year not of four digits, a result outside 0001 to 9999 | no | refused | |
| `[Europe/Paris]` after it (RFC 9557) | no | refused | no zones |
| a date where a moment is wanted, or the reverse | | refused | Temporal: "an exception will be thrown if a PlainXxx type is asked to parse a string with a Z suffix" **[looked up]** |

A refusal is a `Json.Error` at the field, as for any other mismatch. `Instant` and `Date` get `Json.Codec` instances
in the library, as `SafeNat` has, so a field of either type in a marked record converts with nothing more written
(D-c); an author who wants milliseconds as a number says so at the field, with a codec of that name. In OpenAPI they
are `{"type":"string","format":"date-time"}` and `"format":"date"`; a description's text shape has no place for a
format today, and gets one. Http's `date` header uses the same calendar function, which moves from `Http.Date` to
`Date`; reading HTTP dates waits for a feature that needs it.

**As built** (SW-8145, on a provisional yes to D-c): the two instances are in `Json/Codec.sw`, made by
`Json.Codec.formatted`, and a description's shape has `SFormatted "date-time"` beside `SText`. Writing can't refuse (a
codec's `encode` always gives JSON), so a moment outside the years 1 to 9999 is written with the year's own digits and
refused when read. For the same reason the round trip is a law with a range, `Json.decodeEncodeInstant` and
`Json.decodeEncodeDate`, and not `Json.Faithful`, which is about every value. The codecs that write a number instead
aren't built.

## 6. What other libraries do, and regret

All **[looked up]** today, each in the library's own documentation.

- **java.time** (docs.oracle.com, `java.time`): a type for each job (`Instant`, a date, a time, a date-time with no
  zone, with an offset, with a zone), and `Duration` for exact lengths against `Period` for months and days. A day has
  "exactly 86400 subdivisions". *Here:* the split into `Instant` and `Date`, zones at the edge.
- **jiff, Rust** (docs.rs/jiff): "does not support leap seconds"; "parsing a timestamp always requires an offset";
  years -9999 to 9999. *Here:* a bounded range, and the refusal of text with no offset.
- **chrono, Rust** (docs.rs/chrono): a leap second held as a fraction over one second ("Chrono does not try to
  accurately implement leap seconds; it is impossible"); `Date<Tz>` deprecated; `succ` and `pred` panic at the range's
  ends. Its page now opens "Chrono is deprecated and no longer maintained". *Here:* no half-support of leap seconds,
  no date with a zone.
- **time, Rust** (docs.rs/time): dates, times and a date-time with a fixed offset; no zone-aware type, which jiff's
  comparison calls "incapable of doing daylight saving time safe arithmetic". *Here:* no "plus a day" on an `Instant`,
  only on a `Date`.
- **Haskell `time`** (hackage.haskell.org/package/time): `UTCTime` is a `Day` (a day number) and a time within it of
  up to 86,401 s "because of leap-seconds". *Here:* a date as a day number works; a long day leaks into every user.
- **Elm `Time`** (github.com/elm/time): ISO 8601 is "less memory efficient and more confusing"; send milliseconds "for
  any client/server communication you control". *Here:* the dissent that D-c weighs.
- **Temporal, JavaScript** (developer.mozilla.org; tc39.es/proposal-temporal): `Instant`, `PlainDate` and more, made
  because `Date` is one type for every job with loose parsing; in browsers' baseline since this month. *Here:* strict
  reading by type, and clients that can read our forms directly.
- **Go `time`** (pkg.go.dev/time): one `Time` with a wall clock, a monotonic reading and a location, so "`==` compares
  not just the time instant but also the Location and the monotonic clock reading". *Here:* a moment has one
  representation, so equality is the derived one.

The calendar function is Hinnant's `civil_from_days`, public domain, tested by its author on every day for a million
years either side (howardhinnant.github.io/date_algorithms.html).

## 7. Build order

Agent time, five to six hours in all. Steps 1 and 2 are std only; 3 and 4 can run side by side after them.

| # | Step | Model | Estimate |
|---|---|---|---|
| 1 | `Date` in std: the type, `of`, `ofCivil`, `civil`, `year`/`month`/`day`/`weekday`, `addDays`, `daysUntil`, `text`, `read`; the calendar law and the text law; Http's header uses it | Opus (the calendar proof) | 60 to 90 min |
| 2 | `Instant`: below zero if D-b, `Instant.at`, `date`, time-of-day parts, `plus`, `since`; RFC 3339 `text` and `read` with the law and §5's table as tests | Sonnet | 45 min |
| 3 | JSON: the two instances (D-c), the alternative codecs, a format in a description's text shape and in OpenAPI | Sonnet | 30 min |
| 4 | Sql: the two values and kinds, `Plain`, `Stored` and `Ranked` instances with their laws, casts, `kindOf` and the schema file, the check of `TimeZone` and `DateStyle` on connecting | Opus (it generates statements) | 60 min |
| 5 | Agreement on PostgreSQL: moments and dates in the generator; the edges (both ends of the range, a microsecond, 29 February, before 1970, year 1); rows with `infinity`, ` BC` and year 10000 written by hand and seen to be refused | Sonnet | 45 min |
| 6 | `Sql.dayOf`; `least` and `greatest` for the two types | Sonnet | 45 min |
| 7 | The guide's chapter 14, `docs/syntax.md`, and `crossed` in the race service | Sonnet | 30 min |

## 8. Questions for Matt

**D-a. Which types, and no zones.** *The problem:* dates and times are a large family, and each member is a type, a
column kind, a JSON form and laws. *The change:* build two: `Instant` as `timestamptz` and `Date` as `date`, years
0001 to 9999, UTC only. Leave out time of day, `timestamp` without a zone, `interval`, `infinity` and time zones; a
column of those types stays out of the schema file, as now. *What it should do:* the race service, and any service
that records when things happened and on what day, is fully served; "9 o'clock in London" and existing tables that use
`timestamp` are not. *Recommendation:* yes. If one more is wanted first, `timestamp` (for existing databases), read
into a type of its own, never as a moment.

**D-b. A moment before 1970.** *The problem:* `Instant` counts up from 1970 in a `Nat`. A `timestamptz` column can
hold 1969; a service reading one would get a refusal, and a handler couldn't say "fifty years before now". *The
change:* `Instant` holds an `Int`. `Clock.sw`'s constructors and readers change type (`toMicros: Int`), and `Duration`
stays a `Nat`. *What it should do:* every moment a database or RFC 3339 can write in four digits is an `Instant`; a
closed moment costs the checker the same (727 steps for a day's division, measured). *Recommendation:* yes. The other
way is to keep the `Nat` and refuse earlier moments on reading, as a `Nat` column refuses a negative number.

**D-c. Does `at: Instant` in a marked type just convert?** *The problem:* D4176 refuses a bare `Nat` in a marked type
because a number can travel in several ways. A moment can too: RFC 3339 text, or a number of seconds or milliseconds
(Elm's recommendation). *The change:* the library gives `Instant` and `Date` their codecs, as it does `SafeNat`: RFC
3339 and ISO 8601 text. A number is asked for by name at the field. *What it should do:* `crossed: Instant` needs no
mark and can't be misread by a client: the text says what it is, where `1798121281` doesn't say seconds or
milliseconds. *Recommendation:* yes. The other way, a mark on every time field (`@[json.rfc3339]`), is safer against
surprise and noisier in every service.
