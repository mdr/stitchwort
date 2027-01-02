--| A count read before the transaction decides the write in it. Two requests at once make two holds of one place.
import Std (Fail, List, Nat, Result, Sql, Text, Throw)

@[sql]
type Hold = { id: Nat, show: Nat }

type Theatre = { holds: List Hold }

def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id) |> .withMade .id

def taken (show: Nat): Sql.One Theatre Nat := Holds.table.all |> .whereIs .show show |> .total Sql.count

def held (show: Nat): {Sql Theatre, Fail, Throw Text} Bool :=
  let counted := (taken show).fetch
  Sql.transaction (() =>
    if Holds.table.all |> .whereIs .id 0 |> .any |> .fetch then False
    else if counted ≥ 1 then False
    else
      match (Holds.table.add (id => { id, show })).save with
        | Ok _ => True
        | Err _ => False)

--| The same without the read in the transaction: here the lint speaks.
def heldWarned (show: Nat): {Sql Theatre, Fail, Throw Text} Bool :=
  let counted := (taken show).fetch
  Sql.transaction (() =>
    if counted ≥ 1 then False
    else
      match (Holds.table.add (id => { id, show })).save with
        | Ok _ => True
        | Err _ => False)

test "one place, two requests at once: two holds in some order" :=
  (Sql.everyOrder (show => Sql.outcome (() => held show)) { holds = [] } [1, 1]).any (after =>
    after.now.holds.length == 2)
