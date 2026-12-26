-- Moments and days in a database: a column of an `Instant` is PostgreSQL's
-- `timestamptz`, and of a `Date` its `date`. The time a finish is recorded
-- with is the service's own `Clock`, so a test can set it and a theorem can
-- speak of it.
import Std (Bool, Clock, Date, Instant, List, Nat, Option, Sql, byDecision)
import Std.Sql.Kind (IntegerKind, InstantKind, DateKind)

@[sql]
type Finish = { runner: Nat, crossed: Instant }

@[sql]
type Runner = { id: Nat, entered: Date, paid: Option Instant }

type Race = { runners: List Runner, finishes: List Finish }

def Runners.table: Sql.Table Race Runner := Sql.table .runners (key := .id)

def Finishes.table: Sql.Table Race Finish := Sql.table .finishes (key := .runner)

def schema: Sql.Schema := {
  tables = [
    {
      name = "runners",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "entered", kind = DateKind, nullable = False },
        { name = "paid", kind = InstantKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "finishes",
      columns = [
        { name = "runner", kind = IntegerKind, nullable = False },
        { name = "crossed", kind = InstantKind, nullable = False }
      ],
      key = ["runner"],
      unique = [],
      references = []
    }
  ]
}

theorem runnersFit: Runners.table.faults schema = [] := byDecision

theorem finishesFit: Finishes.table.faults schema = [] := byDecision

--| The first finishers of a day, in UTC: from its first moment on, the
--| earliest first.
def firstOn (day: Date) (count: Nat): Sql.Ordered Race Finish Finish :=
  Finishes.table.all
    |> .where (.crossed) (Sql.atLeast (Instant.at day 0 0 0))
    |> .where (.crossed) (Sql.atLeast (Instant.at (day.addDays 1) 0 0 0)).not
    |> .orderBy (.crossed)
    |> .thenBy (Sql.ascending (.runner))
    |> .limit count

--| Record that a runner has crossed the line now.
def finished (runner: Nat): {Clock} Sql.Write Race := Finishes.table.insert { runner, crossed = Clock.now () }

--| Every row that is written is read back as it was, moments and days
--| included: the library's law for every table.
theorem finishReadBack ∀ (finish: Finish):
    Finishes.table.read (Finishes.table.columns.map (.cell finish)) = Ok finish :=
  Finishes.table.readWritten finish

def morning: Instant := Instant.at (Date.of 2026 12 24) 9 30 0

def race: Race := {
  runners = [{ id = 17, entered = Date.of 2026 11 2, paid = None }],
  finishes = [
    { runner = 3, crossed = Instant.at (Date.of 2026 12 25) 0 0 0 },
    { runner = 5, crossed = Instant.at (Date.of 2026 12 24) 23 59 59 (microsecond := 999999) },
    { runner = 9, crossed = morning }
  ]
}

test "the day's finishers, the first of them first" :=
  ((firstOn (Date.of 2026 12 24) 10).run race).map (.runner) == [9, 5]

test "a finish is recorded with the time of the service's clock" :=
  let write := Clock.fixed morning (() => finished 17)
  (write.leaves race).finishes.contains { runner = 17, crossed = morning }

test "a moment is sent as PostgreSQL writes it" :=
  (Clock.fixed morning (() => finished 17)).steps.map (.statement.query.values)
    == [[Some "17", Some "2026-12-24 09:30:00+00"]]

--| How many runners entered in each month, a month being its first day.
def enteredByMonth: Sql.Ordered Race (Sql.Group Date Nat) (Sql.Group Date Nat) :=
  Runners.table.all.groupBy (Sql.monthOf .entered) Sql.count |> .ordered Sql.byKey.ascending

--| How many finished in each year, by the year's first day.
def finishedByYear: Sql.Ordered Race (Sql.Group Date Nat) (Sql.Group Date Nat) :=
  Finishes.table.all.groupBy (Sql.yearOf .crossed) Sql.count |> .ordered Sql.byKey.descending

test "the months and the years, before 1970 too" :=
  let runner := (id: Nat) (entered: Date) => ({ id, entered, paid = None }: Runner)
  let old := {
    runners = [
      runner 1 (Date.of 1969 12 31),
      runner 2 (Date.of 2026 11 2),
      runner 3 (Date.of 1969 12 1),
      runner 4 (Date.of 2025 11 2)
    ],
    finishes = [{ runner = 1, crossed = Instant.at (Date.of 1969 12 31) 23 59 59 }, ..race.finishes]
  }
  (enteredByMonth.run old).map (month => (month.key, month.total))
    == [(Date.of 1969 12 1, 2), (Date.of 2025 11 1, 1), (Date.of 2026 11 1, 1)]
    ∧ (finishedByYear.run old).map (year => (year.key.year, year.total)) == [(2026, 3), (1969, 1)]
