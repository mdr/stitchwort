import Sql.Value (Moment)
import Sql.Wrong (OutOfReach)
import Sql.Kind (InstantKind, DateKind)

-- Tests of columns of moments and days: how they are written, what is read,
-- and what is never sent.

--| A race, for the tests: when it began, and the day it is entered by.
type Sql.Times.Race = { id: Nat, began: Instant, closes: Option Date }

def Sql.Times.Races.table: Sql.Table (List Sql.Times.Race) Sql.Times.Race := {
  name = "races",
  shape = Sql.Shape.of ((id: Nat) (began: Instant) (closes: Option Date) => { id, began, closes })
    |> .with (.id)
    |> .with (.began)
    |> .with (.closes),
  key = Sql.unique (.id),
  rows = state => state,
  put = _ rows => rows,
  stored = _ rows => byComputing
}

--| Moments with the text PostgreSQL gives each.
def Sql.Times.known: List (Instant, Text) := [
  (Instant.at (Date.of 2026 12 24) 14 8 1, "2026-12-24 14:08:01+00"),
  (Instant.at (Date.of 2026 12 24) 14 8 1 (microsecond := 500000), "2026-12-24 14:08:01.5+00"),
  (Instant.at (Date.of 2026 12 24) 14 8 1 (microsecond := 250), "2026-12-24 14:08:01.00025+00"),
  (Instant.ofMicros (-1), "1969-12-31 23:59:59.999999+00"),
  (Instant.at (Date.of 1 1 1) 0 0 0, "0001-01-01 00:00:00+00"),
  (Instant.at (Date.of 9999 12 31) 23 59 59 (microsecond := 999999), "9999-12-31 23:59:59.999999+00")
]

--| A moment and a day past what a column can hold.
def Sql.Times.tooLate: Instant := Instant.at (Date.of 10000 1 1) 0 0 0

test "Sql.Times: moments are written as PostgreSQL writes them, and read back" :=
  Sql.Times.known.map (.fst) |> .map Sql.Times.moment == Sql.Times.known.map (.snd)
    ∧ Sql.Times.known.map (.snd) |> .map Sql.Times.readMoment == Sql.Times.known.map (.fst) |> .map Some

test "Sql.Times: what else a timestamptz column can hold, or another time zone can make of it, is not read" :=
  ["infinity", "-infinity", "0044-03-15 12:00:00+00 BC", "10000-01-01 00:00:00+00", "294276-12-31 23:59:59.999999+00",
        "2026-12-24 15:08:01+01", "2026-12-24 19:38:01+05:30", "2026-12-24 14:08:01", "2026-12-24",
        "24/12/2026 14:08:01 UTC", ""].filterMap Sql.Times.readMoment
    == []

test "Sql.Times: days are written and read as PostgreSQL writes them, and nothing else is read" :=
  [Date.of 2024 2 29, Date.of 1 1 1, Date.of 9999 12 31].map Sql.Times.day == ["2024-02-29", "0001-01-01", "9999-12-31"]
    ∧ Sql.Times.readDay "2024-02-29" == Some (Date.of 2024 2 29)
    ∧ ["infinity", "-infinity", "0044-03-15 BC", "10000-01-01", "12/24/2026", ""].filterMap Sql.Times.readDay == []

test "Sql: a cell that is no moment is refused by its table and column, without the value" :=
  let read := (number: Nat) (began: Text) =>
    (Sql.Times.Races.table.read [
      { name = "id", number = 20, text = Some "1" },
      { name = "began", number, text = Some began },
      { name = "closes", number = 1082, text = None }
    ]).mapError
      (.words)
  read 1184 "2026-12-24 14:08:01+00" == Ok { id = 1, began = Instant.at (Date.of 2026 12 24) 14 8 1, closes = None }
    ∧ read 1184 "infinity"
      == Err
          "races.began: a value that is no timestamptz the library reads: only the years 1 to 9999 in UTC are, not `infinity`, a year BC or a later year"
    ∧ read 1114 "2026-12-24 14:08:01" == Err "races.began: expected timestamptz, and the column's type number is 1114"

test "Sql: conditions on moments send the text and compare the moments" :=
  let noon := Instant.at (Date.of 2026 12 24) 12 0 0
  let state := [
    { id = 1, began = noon, closes = Some (Date.of 2026 12 24) },
    { id = 2, began = noon.minus (Duration.ofMicros 1), closes = None }
  ]
  let races := Sql.Times.Races.table.all
  let late := races.where (.began) (Sql.atLeast noon)
  late.statement
    == { text = "select \"id\", \"began\", \"closes\" from \"races\" where \"began\" >= $1", values = [Moment noon] }
    ∧ late.statement.query.values == [Some "2026-12-24 12:00:00+00"]
    ∧ (late.run state).map (.id) == [1]
    ∧ ((races.where (.closes) (Sql.atMost (Some (Date.of 2027 1 1)))).run state).map (.id) == [1]
    ∧ ((races.orderBy (.began)).run state).map (.id) == [2, 1]

--| Four races on two days, both ends of the first day among them.
def Sql.Times.season: List Sql.Times.Race :=
  let day := Date.of 2024 2 29
  [
    { id = 1, began = Instant.at (day.addDays 1) 0 0 0, closes = None },
    { id = 2, began = Instant.at day 23 59 59 (microsecond := 999999), closes = Some day },
    { id = 3, began = Instant.at day 0 0 0, closes = None },
    { id = 4, began = Instant.at (day.addDays 1) 9 30 0, closes = Some (day.addDays (-1)) }
  ]

test "Sql: moments grouped by their day in UTC" :=
  let day := Date.of 2024 2 29
  let perDay := Sql.Times.Races.table.all.groupBy (Sql.dayOf (.began)) Sql.count |> .ordered Sql.byKey.ascending
  perDay.run Sql.Times.season == [{ key = day, total = 2 }, { key = day.addDays 1, total = 2 }]
    ∧ perDay.statement.text
      == "select \"key\", \"total\" from (select (\"began\" at time zone 'UTC')::date as \"key\", count(*) as \"total\" from \"races\" group by (\"began\" at time zone 'UTC')::date) as \"groups\" order by \"key\""
    ∧ perDay.read [
      { name = "key", number = 1082, text = Some "2024-02-29" },
      { name = "total", number = 20, text = Some "2" }
    ]
      == Ok { key = day, total = 2 }

test "Sql: a day chosen beside an order by its moment has a name of its own" :=
  let days :=
    Sql.Times.Races.table.all.orderBy (.began)
      |> .select (Sql.Choice.of ((day: Date) => day) |> .with (Sql.dayOf (.began)))
  days.statement.text
    == "select (\"began\" at time zone 'UTC')::date as \"day in UTC\" from \"races\" order by \"began\""
    ∧ (days.run Sql.Times.season).map .day == [29, 29, 1, 1]

test "Sql: the races of one day, asked by the day and by its range" :=
  let day := Date.of 2024 2 29
  let races := Sql.Times.Races.table.all
  let onDay := races.whereThat ((Sql.dayOf (.began)).passes (Sql.is day))
  let within :=
    races.where (.began) (Sql.atLeast (Instant.at day 0 0 0))
      |> .where (.began) (Sql.atLeast (Instant.at (day.addDays 1) 0 0 0)).not
  let before :=
    races.where (.began) (Sql.atLeast (Instant.at day 0 0 0))
      |> .where (.began) (Sql.lessThan (Instant.at (day.addDays 1) 0 0 0))
  (onDay.run Sql.Times.season).map .id == [2, 3]
    ∧ within.run Sql.Times.season == onDay.run Sql.Times.season
    ∧ before.run Sql.Times.season == onDay.run Sql.Times.season
    ∧ before.statement.text.endsWith "where (\"began\" >= $1) and (\"began\" < $2)"
    ∧ ((races.where (.began) (Sql.moreThan (Instant.at (day.addDays 1) 0 0 0))).run Sql.Times.season).map .id == [4]
    ∧ ((races.where (.closes) (Sql.lessThan (Some day))).run Sql.Times.season).map .id == [4]
    ∧ onDay.statement.text.endsWith "where (\"began\" at time zone 'UTC')::date = $1"

test "Sql: the earliest and the latest, of moments and of days" :=
  let races := Sql.Times.Races.table.all
  let none := races.whereIs (.id) 9
  (races.total (Sql.the (.began)).least).run Sql.Times.season == Some (Instant.at (Date.of 2024 2 29) 0 0 0)
    ∧ (races.total (Sql.the (.began)).greatest).run Sql.Times.season == Some (Instant.at (Date.of 2024 3 1) 9 30 0)
    ∧ (races.total (Sql.the (.closes)).least).run Sql.Times.season == Some (Date.of 2024 2 28)
    ∧ (races.total (Sql.dayOf (.began)).greatest).run Sql.Times.season == Some (Date.of 2024 3 1)
    ∧ (none.total (Sql.the (.began)).least).run Sql.Times.season == None
    ∧ (races.total (Sql.the (.began)).least).statement.text == "select min(\"began\") from \"races\""

test "Sql: days and moments grouped by their month, and by their year, before 1970 too" :=
  let races := Sql.Times.Races.table.all
  let old := { id = 5, began = Instant.at (Date.of 1969 12 31) 23 0 0, closes = Some (Date.of 1968 2 29) }
  let rows := [old, ..Sql.Times.season]
  let months := races.groupBy (Sql.monthOf .began) Sql.count |> .ordered Sql.byKey.ascending
  let years := races.groupBy (Sql.yearOf .closes) Sql.count |> .ordered Sql.byKey.ascending
  (months.run rows).map (group => (group.key, group.total))
    == [(Date.of 1969 12 1, 1), (Date.of 2024 2 1, 2), (Date.of 2024 3 1, 2)]
    ∧ (years.run rows).map .key == [Some (Date.of 1968 1 1), Some (Date.of 2024 1 1), None]
    ∧ months.statement.text.contains "group by date_trunc('month', (\"began\" at time zone 'UTC'))::date"
    ∧ years.statement.text.contains "group by date_trunc('year', \"closes\"::timestamp)::date"
    ∧ (races.whereThat ((Sql.monthOf .began).passes (Sql.is (Date.of 2024 3 1)))).statement.text.endsWith
        "where date_trunc('month', (\"began\" at time zone 'UTC'))::date = $1"

test "Sql: a bound on the latest moment of a group" :=
  let after := Instant.at (Date.of 2024 3 1) 9 0 0
  let late :=
    Sql.Times.Races.table.all.groupBy (Sql.dayOf (.began)) (Sql.the (.began)).greatest
      |> .having .total (Sql.atLeast after)
  (late.run Sql.Times.season).map .key == [Date.of 2024 3 1] ∧ late.statement.values == [Moment after]

test "Sql: a moment or a day no column can hold is not sent" :=
  let races := Sql.Times.Races.table.all
  let before := Date.of 0 12 31
  (Sql.Times.Races.table.insert { id = 1, began = Sql.Times.tooLate, closes = None }).refused
    == Some (Sql.Clash.CantHold "races" "began" Sql.Unheld.OutsideYears)
    ∧ (Sql.Times.Races.table.insert { id = 1, began = Instant.ofMicros 0, closes = Some before }).refused
      == Some (Sql.Clash.CantHold "races" "closes" Sql.Unheld.OutsideYears)
    ∧ [
      races.where (.began) (Sql.is Sql.Times.tooLate),
      races.where (.began) (Sql.atMost Sql.Times.tooLate),
      races.where (.began) (Sql.atLeast Sql.Times.tooLate),
      races.where (.closes) (Sql.atLeast (Some before))
    ].map
      (.statement.text.drop 44)
      == ["where \"began\" <> \"began\"", "where \"began\" = \"began\"", "where \"began\" <> \"began\"",
        "where \"closes\" = \"closes\""]

test "Sql.Plain: what stands for a day outside the years 1 to 9999 is no text of a day" :=
  let day: Date := { days = -719163 }
  Sql.Times.day day == "outside 1-9999 -719163"
    ∧ (Sql.Plain.ofDate.read "0000-12-31", Sql.Plain.ofInstant.read "soon")
      == (Err (OutOfReach DateKind), Err (OutOfReach InstantKind))
