-- expect-error: E-UNKNOWN-NAME
-- `schema` has an error, and `latest` asks for a proof about it. The proof
-- can't be decided with `schema` unknown, so `latest` waits for the error
-- to be fixed: it has no error of its own to report, where it used to give
-- forty lines from inside the library on what didn't compute (SW-8079).
import Std (Bool, Nat, Sql, Text, byDecision)
import Std.Sql.Kind (TextKind, IntegerKind)

def schema: Sql.Schema := {
  tables = [
    {
      name = "events",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "parcel", kind = NatKind, nullable = False },
        { name = "kind", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    }
  ]
}

type Latest = { parcel: Nat, kind: Text }

def latest: Sql.Checked schema () Latest := {
  written = Sql.written "select distinct on (parcel) parcel, kind from events order by parcel, id desc"
    (Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind }) |> .column "parcel" .parcel |> .column "kind" .kind),
  fits = byDecision
}
