-- Keys to group by found through an instance of the program's own. The value
-- it gives carries its SQL with it, so this one is odd and not false.
import Std (IO, List, Nat, Sql)

@[sql]
type Sale = { id: Nat, room: Nat, day: Nat }

type Shop = { sales: List Sale }

def sales: Sql.Table Shop Sale := Sql.table .sales (key := .id)

type ByRoom = | ByRoom

--| Says room and groups by day, in the text and on the model alike.
instance ByRoom.key: Sql.GroupKey ByRoom Sale Nat := { keys = _ => Sql.GroupKeys.last (Sql.the .day) }

def counts: Sql.Groups Shop (Nat, Nat) Nat := sales.all.groupByAll (Sql.the .id, ByRoom.ByRoom) Sql.count

--| Sent: `group by "id", "day"`, and PostgreSQL answers the same.
theorem byDay: (counts.run { sales = [{ id = 1, room = 7, day = 3 }] }).map .key = [(1, 3)] := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${counts.statement}"
