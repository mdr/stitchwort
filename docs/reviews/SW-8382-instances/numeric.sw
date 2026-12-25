-- An amount in another unit than the column's.
import Std (Int, IO, List, Nat, Sql, Text)

type Minutes = new Nat

instance Minutes.stored: Sql.Stored Minutes := Sql.Stored.through (.value) Minutes (time => byComputing)

--| In seconds, and the column holds minutes.
instance Minutes.numeric: Sql.Numeric Minutes := { amount = time => Some (60 * time.value.toInt) }

@[sql]
type Task = { id: Nat, took: Minutes }

type Work = { tasks: List Task }

def tasks: Sql.Table Work Task := Sql.table .tasks (key := .id)

def work: Work := { tasks = [{ id = 1, took = Minutes 2 }, { id = 2, took = Minutes 3 }] }

--| Sent: `select cast(coalesce(sum("took"), 0) as bigint) from "tasks"`.
def seconds: Sql.One Work Int := tasks.all.total (Sql.the .took).sumOrZero

--| PostgreSQL answers 5.
theorem fiveMinutes: seconds.run work = 300 := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${seconds.statement}"
