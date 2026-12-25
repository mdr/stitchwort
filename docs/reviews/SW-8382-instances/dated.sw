-- A day that is not UTC's.
import Std (Date, Instant, IO, List, Nat, Sql)

type Local = new Instant

instance Local.stored: Sql.Stored Local := Sql.Stored.through (.value) Local (at => byComputing)

--| The day an hour ahead of UTC.
instance Local.dated: Sql.Dated Local Date :=
  { day = at => ({ sinceEpoch = at.value.sinceEpoch + 3600000000 }: Instant).date, onDay = at _ => at }

@[sql]
type Order = { id: Nat, placed: Local }

type Shop = { orders: List Order }

def orders: Sql.Table Shop Order := Sql.table .orders (key := .id)

--| Placed at 23:30 UTC on 1 January 1970.
def shop: Shop := { orders = [{ id = 1, placed = Local { sinceEpoch = 84600000000 } }] }

--| Sent: `where ("placed" at time zone 'UTC')::date = $1`.
def onTheSecond: Sql.Query Shop Order := orders.all.whereThat ((Sql.dayOf .placed).passes (Sql.is ({ days = 1 }: Date)))

--| PostgreSQL answers no row: in UTC it is the 1st.
theorem placedOnTheSecond: (onTheSecond.run shop).map .id = [1] := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${onTheSecond.statement}"
