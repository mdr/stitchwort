-- What the start says to a program whose schema has `rooms` and `bookings`,
-- with the reference from the one to the other (`with`) or without it (keys.sh).
-- `stitchwort run start.sw -- PORT DATABASE with|without [ACCEPTED …]`.
import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Postgres, Sql, Text)
import Std.Sql.Kind (IntegerKind)

def shape (name: Text) (columns: List Text) (references: List Sql.Schema.Reference): Sql.Schema.Table := {
  name,
  columns = columns.map (name => { name, kind = IntegerKind, nullable = False }),
  key = ["id"],
  unique = [],
  references
}

def schema (linked: Bool): Sql.Schema := {
  tables = [
    shape "rooms" ["id"] [],
    shape "bookings" ["id", "room"] [if linked => { column = "room", target = "rooms", key = "id" }]
  ]
}

type Nothing = { nothing: List Nat }

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, database, linked, ..accepted] =>
    let said := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Fail.toResult (() =>
            Sql.overPostgres
              [db := Nothing]
              { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database }
              (schema (linked == "with"))
              (tables := [])
              (accepted := accepted)
              (notes := notes => notes.forEach (note => IO.printError "note: ${note}"))
              (() => "started")))))
    IO.print
      (match said with
        | Ok text => text
        | Err why => why)
  | _ => Fail.fail "usage: PORT DATABASE with|without [ACCEPTED …]"
