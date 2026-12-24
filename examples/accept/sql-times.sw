-- Moments and days in a database: a column of an `Instant` is PostgreSQL's
-- `timestamptz`, and of a `Date` its `date`. The time a finish is recorded
-- with is the service's own `Clock`, so a test can set it and a theorem can
-- speak of it.
import Std (Bool, Clock, Date, Instant, List, Nat, Option, Sql, Text, byDecision)
import Std.Sql.Kind (IntegerKind, InstantKind, DateKind)

type Finish = { runner: Nat, crossed: Instant }
type Runner = { id: Nat, entered: Date, paid: Option Instant }
type Race = { runners: List Runner, finishes: List Finish }

def Runners.table: Sql.Table Race Runner :=
  Sql.table "runners"
    (.runners)
    (Sql.Shape.of ((id: Nat) (entered: Date) (paid: Option Instant) => { id, entered, paid })
      |> .with (.id)
      |> .with (.entered)
      |> .with (.paid))
    (whole := runner => byComputing)
    (key := (.id))

def Finishes.table: Sql.Table Race Finish :=
  Sql.table "finishes"
    (.finishes)
    (Sql.Shape.of ((runner: Nat) (crossed: Instant) => { runner, crossed }) |> .with (.runner) |> .with (.crossed))
    (whole := finish => byComputing)
    (key := (.runner))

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
