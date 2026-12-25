-- A service whose writes take as long as the table `pause` says (long.sh):
-- what becomes of one that takes too long, waits for a lock, or is running
-- when the service is asked to stop?
--
--   stitchwort run long.sw -- DBPORT PORT USER
--
-- `POST /alone` adds 1 to row 1 by a write outside a transaction, `POST
-- /within` by one in a transaction, and `POST /late` to row 2, whose pause
-- comes at `COMMIT`. `GET /ping` asks the database nothing.
import Std (Clock, Entropy, Fail, Http, IO, List, Nat, Net, Option, Postgres, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Get, Post)
import Std.Sql.Kind (IntegerKind)

@[sql]
type Show = { id: Nat, held: Nat }

type Shop = { shows: List Show }

def Shows.table: Sql.Table Shop Show := Sql.table .shows (key := .id)

def schema: Sql.Schema :=
  let number := (name: Text) => ({ name, kind = IntegerKind, nullable = False }: Sql.Schema.Column)
  { tables = [{ name = "shows", columns = [number "id", number "held"], key = ["id"], unique = [], references = [] }] }

def add (id: Nat): {Sql Shop, Fail} Response :=
  let _ := (Shows.table.set [Sql.to (.held) 1] (.id) (Sql.is id)).save
  Http.ok "saved"

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.fixed Post (Path.from "alone") (() => add 1),
      Route.fixed Post (Path.from "within") (() => Sql.transaction (busy := Http.busy) (() => add 1)),
      Route.fixed Post (Path.from "late") (() => Sql.transaction (busy := Http.busy) (() => add 2)),
      Route.fixed Get (Path.from "ping") (() => Http.ok "pong")
    ]
    request

def main (): {IO, Fail, Partial} () := match IO.args () with
  | [dbPort, port, user] => Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Sql.overPostgres
          { address = { host = "127.0.0.1", port = (Postgres.portOf dbPort).getOr 0 }, user, database = "desk" }
          schema
          (accepted := accepted)
          (tables := [Shows.table.described])
          (() => Http.serveWith (port := (Postgres.portOf port).getOr 0) (request => respond request)))))
  | _ => Fail.fail "usage: DBPORT PORT USER"

--| The pauses, which the start would stop for.
def accepted: List Text := ["shows: the constraint slow_late: TRIGGER DEFERRABLE INITIALLY DEFERRED",
  "shows: the constraint slow_late is deferrable", "shows: the trigger slow", "shows: the trigger slow_late"]
