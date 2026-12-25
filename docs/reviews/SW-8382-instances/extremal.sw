-- A least and a greatest in another unit than the column's.
import Std (Int, IO, List, Nat, Option, Sql, Text)

type Minutes = new Nat

instance Minutes.stored: Sql.Stored Minutes := Sql.Stored.through (.value) Minutes (time => byComputing)

instance Minutes.extremal: Sql.Extremal Minutes Int := { present = time => Some (60 * time.value.toInt) }

@[sql]
type Task = { id: Nat, took: Minutes }

type Work = { tasks: List Task }

def tasks: Sql.Table Work Task := Sql.table .tasks (key := .id)

def work: Work := { tasks = [{ id = 1, took = Minutes 2 }, { id = 2, took = Minutes 3 }] }

--| Sent: `select max("took") from "tasks"`.
def longest: Sql.One Work (Option Int) := tasks.all.total (Sql.the .took).greatest

--| PostgreSQL answers 3.
theorem threeMinutes: longest.run work = Some 180 := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${longest.statement}"
