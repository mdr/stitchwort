-- What the start says to a program whose schema names these tables, each
-- like `bookings` (partitioned.sh): one partition alone, or a table and its
-- partition. `stitchwort run part.sw -- PORT DATABASE TABLE …`.
import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Postgres, Sql, Text)
import Std.Sql.Kind (IntegerKind)

def shape (name: Text): Sql.Schema.Table := {
  name,
  columns = ["id", "starts", "ends"].map (name => { name, kind = IntegerKind, nullable = False }),
  key = ["id"],
  unique = [],
  references = []
}

type Nothing = { nothing: List Nat }

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, database, ..tables] =>
    let said := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Fail.toResult (() =>
            Sql.overPostgres
              [db := Nothing]
              { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database }
              { tables = tables.map shape }
              (tables := [])
              (notes := notes => notes.forEach (note => IO.printError "note: ${note}"))
              (() => "started")))))
    let told := match said with
      | Ok text => text
      | Err why => why
    IO.print "${tables.joinWith ", "}: ${told}"
  | _ => Fail.fail "usage: PORT DATABASE TABLE …"
