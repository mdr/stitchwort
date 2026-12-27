-- `read` takes more texts than `write` sends. The law `back` is of the
-- texts written, so rows that something else wrote are read as values that
-- the database doesn't hold.
import Std (IO, List, Nat, Option, Result, Sql, Text)
import Std.Sql.Kind (IntegerKind)

type Size = | Small | Large

--| Ten and above is large, and is written as 10.
def Size.of (number: Nat): Size := if number < 10 then Small else Large

instance Size.stored: Sql.Stored Size := {
  kind = IntegerKind,
  nullable = False,
  write = match
    | Small => Sql.Value.Whole 1
    | Large => Sql.Value.Whole 10,
  read = text => ((Sql.Stored.the: Sql.Stored Nat).read text).map Size.of,
  unheld = _ => None,
  back = cases
}

@[sql]
type Box = { id: Nat, size: Size }

type Store = { boxes: List Box }

def boxes: Sql.Table Store Box := Sql.table .boxes (key := .id)

--| What the program reads of a row (1, 12).
theorem readAsLarge: boxes.read [
      { name = "id", number = 20, text = Some "1" },
      { name = "size", number = 20, text = Some "12" }
    ]
      = Ok { id = 1, size = Large } :=
  byComputing

--| Sent: `where "size" = $1` with 10.
def large: Sql.Query Store Box := boxes.all.where .size (Sql.is Large)

--| PostgreSQL answers no row of the table that `readAsLarge` reads.
theorem largeFound: (large.run { boxes = [{ id = 1, size = Large }] }).map .id = [1] := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${large.statement}"
