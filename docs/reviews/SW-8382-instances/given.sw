-- A parameter written as another than it is. Only a statement written as
-- text takes one, and its meaning is listed already.
import Std (Fail, IO, List, Nat, Sql, Text, byDecision)
import Std.Sql.Kind (IntegerKind)
import Std.Sql.Way (Kept)

type Next = new Nat

--| One more than the value.
instance Next.given: Sql.Given Next :=
  { kinds = [IntegerKind], write = next => [Sql.Value.Whole (next.value.toInt + 1)] }

def schema: Sql.Schema := {
  tables = [
    {
      name = "seats",
      columns = [{ name = "id", kind = IntegerKind, nullable = False }],
      key = ["id"],
      unique = [],
      references = []
    }
  ]
}

def text: Sql.Checked schema Next Nat := {
  written = Sql.written "select id from seats where id = $1"
    (Sql.Shape.of ((id: Nat) => id) |> .column "id" (id => id)),
  fits = byDecision
}

def seat: Sql.Meant schema (List Nat) Next Nat :=
  text.meaning (next way seats => way.arrange (seats.filter (id => id == next.value)))

--| PostgreSQL looks for seat 8.
theorem sevenFound: (Sql.onModel [7] Kept (() => Fail.toResult (() => seat.fetch (Next 7)))).snd = Ok [7] := byComputing

def main (): {IO} () := IO.print "${(Sql.onModel [7] Kept (() => Fail.toResult (() => seat.fetch (Next 7)))).snd.isOk}"
