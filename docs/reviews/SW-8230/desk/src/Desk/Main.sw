-- One room's bookings. The database checks that each ends after it starts,
-- which the writes know nothing of. `stitchwort run Desk.Main.main -- DBPORT DATABASE PORT`.
namespace Desk.Main

import Std (Clock, Entropy, Fail, Http, IO, List, Nat, Net, Postgres, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Post, Put)

type Booking = { id: Nat, starts: Nat, ends: Nat }

type Room = { bookings: List Booking }

def Bookings.table: Sql.Table Room Booking :=
  Sql.table "bookings"
    (.bookings)
    (Sql.Shape.of (id starts ends => { id, starts, ends }) |> .with (.id) |> .with (.starts) |> .with (.ends))
    (whole := booking => byComputing)
    (key := (.id))

@[json]
type Asked = { id: SafeNat, starts: SafeNat, ends: SafeNat }

def Asked.booking (asked: Asked): Booking :=
  { id = asked.id.toNat, starts = asked.starts.toNat, ends = asked.ends.toNat }

def answered (saved: Result () Sql.Clash): {Throw ApiError} Response := match saved with
  | Ok _ => Http.ok "saved"
  | Err clash => Http.refuse Status.conflict "clash" "${clash}"

def added (asked: Asked): {Sql Room, Fail, Throw ApiError} Response :=
  answered (Bookings.table.insert asked.booking).save

def moved (asked: Asked): {Sql Room, Fail, Throw ApiError} Response :=
  answered (Bookings.table.change asked.booking).save

@[json]
type Both = { first: Asked, second: Asked }

--| Two bookings in one transaction, each a write of its own.
def bothAdded (both: Both): {Sql Room, Fail, Throw ApiError} Response := Sql.transaction (() =>
  let _ := added both.first
  added both.second)

def dropped (id: Nat): {Sql Room, Fail, Throw ApiError} Response :=
  answered (Bookings.table.delete (.id) (Sql.is id)).save

def listed: {Sql Room, Fail} Response :=
  Http.ok ((Bookings.table.all |> .orderBy (.id)).fetch.map (b => "${b.id}: ${b.starts} to ${b.ends}"))

def respond (request: Request): {Throw ApiError, Fail, Sql Room} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "bookings" |> .body Asked) added,
      Route.on Post (Path.from "both" |> .body Both) bothAdded,
      Route.on Put (Path.from "bookings" |> .body Asked) moved,
      Route.on Delete (Path.from "bookings" |> .hole (Hole.nat "id")) dropped,
      Route.fixed Get (Path.from "bookings") (() => listed)
    ]
    request

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def main (): {IO, Fail, Partial} () := match (IO.args ()) with
  | [dbPort, database, port] => Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Sql.overPostgres
          { address = { host = "127.0.0.1", port = dbPort.toNat.getOr 5432 }, user = "desk", database }
          Desk.Schema.current
          (tables := [Bookings.table.described])
          (notes := noted)
          (() => Http.serveWith (port := port.toNat.getOr 8080) (request => respond request)))))
  | _ => Fail.fail "usage: DBPORT DATABASE PORT"
