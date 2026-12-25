-- Words that are not the ones the column holds.
import Std (IO, List, Nat, Sql, Text)

type Name = new Text

instance Name.stored: Sql.Stored Name := Sql.Stored.through (.value) Name (name => byComputing)

--| As if capitals made no difference.
instance Name.worded: Sql.Worded Name := { words = name => Some name.value.toAsciiLower }

@[sql]
type Guest = { id: Nat, name: Name }

type Party = { guests: List Guest }

def guests: Sql.Table Party Guest := Sql.table .guests (key := .id)

def party: Party := { guests = [{ id = 1, name = Name "Zoe" }, { id = 2, name = Name "ann" }] }

--| Sent: `order by "name" collate "C"`.
def byName: Sql.Ordered Party Guest Guest := guests.all.ordered (Sql.byCodePoint .name).ascending

--| PostgreSQL answers 1, 2: `Zoe` is before `ann` in the `C` collation.
theorem annFirst: (byName.run party).map .id = [2, 1] := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${byName.statement}"
