-- An order that puts a null first, for a type of the program's own that is
-- held as a null.
import Std (IO, List, Nat, Option, Result, Sql, Text)
import Std.Sql.Kind (IntegerKind)

type Due = | Overdue | OnDay (day: Nat)

theorem dayBack ∀ [auto stored: Sql.Stored Nat] (day: Nat):
    (stored.read (stored.write day).sent).map OnDay = Ok (OnDay day) :=
  rewrite stored.back day

--| Overdue is held as a null.
instance Due.stored: Sql.Stored Due := {
  kind = IntegerKind,
  nullable = True,
  write = match
    | Overdue => Sql.Value.Null
    | OnDay day => Sql.Value.Whole day.toInt,
  read = match
    | None => Ok Overdue
    | Some text => ((Sql.Stored.the: Sql.Stored Nat).read (Some text)).map OnDay,
  unheld = match
    | Overdue => None
    | OnDay day => (Sql.Stored.the: Sql.Stored Nat).unheld day,
  back = match
    | Overdue => byComputing
    | OnDay day => dayBack day
}

instance Due.ranked: Sql.Ranked Due := {
  rank = match
    | Overdue => (0, [0 - 1])
    | OnDay day => (0, [day.toInt])
}

@[sql]
type Job = { id: Nat, due: Due }

type Shop = { jobs: List Job }

def jobs: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def shop: Shop := { jobs = [{ id = 1, due = OnDay 3 }, { id = 2, due = Overdue }] }

--| PostgreSQL answers 1, 2: ascending puts nulls last.
theorem overdueFirst: ((jobs.all.orderBy .due).run shop).map .id = [2, 1] := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${(jobs.all.orderBy .due).statement}"
