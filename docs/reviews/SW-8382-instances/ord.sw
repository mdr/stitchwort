-- `Ord` has laws, and the opposite order keeps them all. Given by name, it
-- makes the least of a plain `Nat` column its greatest.
import Std (Int, IO, List, Nat, Option, Ord, Sql)

def opposite [auto ord: Ord a]: Ord a :=
  Ord.fromCompare
    [decEq := ord.eq]
    (x y => ord.compare y x)
    (x y same => (ord.equal y x same).flipped)
    (x y => ord.flip y x)
    (x y z first second => ord.trans z y x second first)

@[sql]
type Task = { id: Nat, minutes: Nat }

type Work = { tasks: List Task }

def tasks: Sql.Table Work Task := Sql.table .tasks (key := .id)

def work: Work := { tasks = [{ id = 1, minutes = 2 }, { id = 2, minutes = 3 }] }

--| Sent: `select min("minutes") from "tasks"`.
def shortest: Sql.One Work (Option Int) := tasks.all.total ((Sql.the .minutes).least [ordered := opposite])

--| PostgreSQL answers 2.
theorem shortestIsThree: shortest.run work = Some 3 := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${shortest.statement}"
