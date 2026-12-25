-- What the start says to a program whose schema has `rooms` and `bookings`,
-- where the key of `bookings` is the column KEY, or no column (`none`) (keys.sh).
-- `stitchwort run start.sw -- PORT DATABASE KEY [ACCEPTED …]`.
import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Postgres, Sql, Text)
import Std.Sql.Kind (IntegerKind)

def shape (name: Text) (columns key: List Text): Sql.Schema.Table := {
  name,
  columns = columns.map (name => { name, kind = IntegerKind, nullable = False }),
  key,
  unique = [],
  references = []
}

def schema (key: Text): Sql.Schema :=
  { tables = [shape "rooms" ["id"] ["id"], shape "bookings" ["id", "room"] [if key != "none" => key]] }

type Nothing = { nothing: List Nat }

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, database, key, ..accepted] =>
    let said := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Fail.toResult (() =>
            Sql.overPostgres
              [db := Nothing]
              { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database }
              (schema key)
              (tables := [])
              (accepted := accepted)
              (notes := notes => notes.forEach (note => IO.printError "note: ${note}"))
              (() => "started")))))
    IO.print
      (match said with
        | Ok text => text
        | Err why => why)
  | _ => Fail.fail "usage: PORT DATABASE KEY [ACCEPTED …]"
