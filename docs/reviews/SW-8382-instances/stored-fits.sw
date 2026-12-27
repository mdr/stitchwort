-- `unheld` says that no column can hold a value which columns do hold. The
-- library then sends a comparison that nothing passes.
import Std (IO, List, Nat, Option, Sql)

type Ticket = new Nat

instance Ticket.stored: Sql.Stored Ticket := { Sql.Stored.through (.value) Ticket (ticket => byComputing) |
  unheld = ticket => if ticket.value < 1000 then None else Some Sql.Unheld.OutsideBigint
}

@[sql]
type Seat = { id: Nat, ticket: Ticket }

type Hall = { seats: List Seat }

def seats: Sql.Table Hall Seat := Sql.table .seats (key := .id)

def hall: Hall := { seats = [{ id = 1, ticket = Ticket 1000 }] }

--| Sent: `where "ticket" <> "ticket"`.
def thousandth: Sql.Query Hall Seat := seats.all.where .ticket (Sql.is (Ticket 1000))

--| PostgreSQL answers no row, whatever the table holds.
theorem thousandthFound: (thousandth.run hall).map .id = [1] := byComputing

--| The text, to be sure of it.
theorem sent: thousandth.statement
      = { text = "select \"id\", \"ticket\" from \"seats\" where \"ticket\" <> \"ticket\"", values = [] } :=
  byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${thousandth.statement}"
