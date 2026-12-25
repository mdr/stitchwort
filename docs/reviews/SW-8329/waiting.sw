-- A service one of whose requests meets a conflict on every try
-- (waiting.sh): who else waits while it tries again?
--
--   stitchwort run waiting.sw -- DBPORT PORT TRIES
--
-- `POST /fight` reads row 1, lets a rival change it (another connection,
-- made by the server itself in `select rival('…')`), and then changes it.
-- `POST /stay` is refused by an exclusion constraint each time. `GET /ping`
-- asks the database nothing, and `GET /count` one thing.
import Std (Clock, Entropy, Fail, Http, IO, List, Nat, Net, Option, Postgres, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)
import Std.Sql.Answer (Cells)
import Std.Sql.Kind (IntegerKind)

@[sql]
type Show = { id: Nat, held: Nat }

type Shop = { shows: List Show }

def Shows.table: Sql.Table Shop Show := Sql.table .shows (key := .id)

def schema: Sql.Schema :=
  let number := (name: Text) => ({ name, kind = IntegerKind, nullable = False }: Sql.Schema.Column)
  { tables = [{ name = "shows", columns = [number "id", number "held"], key = ["id"], unique = [], references = [] }] }

def rival (text: Text): {Sql Shop, Fail} () := match Sql.ask { text = "select rival('${text}')", values = [] } with
  | Sql.Answer.Broken why => Fail.fail why
  | _ => ()

def fight (): {Sql Shop, Fail, Throw ApiError} Response := Sql.transaction (busy := Http.busy) (() =>
  let rows := Shows.table.all.fetch
  rival "update shows set held = held + 1 where id = 1"
  let _ := (Shows.table.set [Sql.to (.held) rows.length] (.id) (Sql.is 1)).save
  Http.ok "saved")

--| Shows 2 and 3 may not hold the same number.
def stay (): {Sql Shop, Fail, Throw ApiError} Response := Sql.transaction (busy := Http.busy) (() =>
  let _ := (Shows.table.set [Sql.to (.held) 3] (.id) (Sql.is 2)).save
  Http.ok "saved")

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.fixed Post (Path.from "fight") fight,
      Route.fixed Post (Path.from "stay") stay,
      Route.fixed Get (Path.from "ping") (() => Http.ok "pong"),
      Route.fixed Get (Path.from "count") (() => Http.ok "${Shows.table.all.fetch.length} shows")
    ]
    request

def main (): {IO, Fail, Partial} () := match (IO.args ()).map .toNat with
  | [Some dbPort, Some port, Some tries] => Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Sql.overPostgres
          { address = { host = "127.0.0.1", port = dbPort }, user = "desk", database = "desk" }
          schema
          (tries := tries)
          (accepted := ["shows: the constraint apart: EXCLUDE USING btree (held WITH =) WHERE ((id > 1))"])
          (tables := [Shows.table.described])
          (() => Http.serveWith (port := port) (request => respond request)))))
  | _ => Fail.fail "usage: DBPORT PORT TRIES"
