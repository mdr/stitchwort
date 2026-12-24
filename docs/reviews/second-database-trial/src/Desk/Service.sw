-- The service: what each request does with the building's database.
namespace Desk.Service
import Desk (
  Bookings,
  Booking,
  Building,
  Room,
  Standing,
  Tables,
  book,
  bookingById,
  cancel,
  free,
  inTheWay,
  inTheWayOf,
  longestStanding,
  move,
  newPerson,
  newRoom,
  onDay,
  roomById,
  roomsByName
)
import Desk.Schema (Schema)
import Std (
  Clock,
  Date,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Instant,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  SafeNat,
  Sql,
  Text,
  Throw
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Post)
import Std.Sql.Clash (Missing, NoSuchRow, Taken)

@[json]
type NewRoom = { name: Text, seats: SafeNat, floor: SafeNat }

@[json]
type NewPerson = { email: Text }

@[json]
type Ask = {
  person: SafeNat,
  starts: Instant,
  ends: Instant,
  note: Option Text
}

@[json]
type Times = { starts: Instant, ends: Instant }

@[json]
type Busy = {
  @[json.digits] room: Nat,
  name: Text,
  day: Date,
  @[json.digits] bookings: Nat
}

def roomAdded (new: NewRoom): {Sql Building, Fail, Throw ApiError} Response :=
  match (newRoom new.name new.seats.toNat new.floor.toNat).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Taken _) => Http.refuse Status.conflict "name_taken" "there is a room of that name"
    | Err _ => Http.refuse Status.conflict "not_added" "the room could not be added"

def personAdded (new: NewPerson): {Sql Building, Fail, Throw ApiError} Response := match (newPerson new.email).save with
  | Ok id => Http.created [codec := Json.digits] id
  | Err (Taken _) => Http.refuse Status.conflict "email_taken" "there is a person with that email"
  | Err _ => Http.refuse Status.conflict "not_added" "the person could not be added"

--| Books a room if nobody has it then. It looks and writes in one
--| transaction, so no other request can book in between.
def reserve (room: Nat) (ask: Ask) (made: Instant): {Sql Building, Fail, Throw ApiError} Response :=
  Sql.transaction (() =>
    match (roomById room).first.fetch with
      | None => Http.refuse Status.notFound "no_such_room" "no room has that number"
      | Some _ =>
        match (inTheWay room ask.starts ask.ends).first.fetch with
          | Some _ => Http.refuse Status.conflict "room_taken" "the room is taken for some of that time"
          | None =>
            match (book room ask.person.toNat ask.starts ask.ends ask.note made).save with
              | Ok id => Http.created [codec := Json.digits] id
              | Err (Missing _ _ _) => Http.refuse Status.unprocessable "no_such_person" "no person has that number"
              | Err _ => Http.refuse Status.conflict "not_booked" "the room could not be booked")

def booked (room: Nat) (ask: Ask): {Clock, Sql Building, Fail, Throw ApiError} Response :=
  if ask.starts < ask.ends then reserve room ask (Clock.now ())
  else Http.refuse Status.unprocessable "ends_before_start" "a booking ends after it starts"

--| Gives a booking other times, in the room it has.
def reschedule (id: Nat) (times: Times): {Sql Building, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (bookingById id).first.fetch with
    | None => Http.refuse Status.notFound "no_such_booking" "no booking has that number"
    | Some booking =>
      match (inTheWayOf id booking.room times.starts times.ends).first.fetch with
        | Some _ => Http.refuse Status.conflict "room_taken" "the room is taken for some of that time"
        | None =>
          match (move id times.starts times.ends).save with
            | Ok _ => Http.noContent
            | Err _ => Http.refuse Status.conflict "not_moved" "the booking could not be moved")

def moved (id: Nat) (times: Times): {Sql Building, Fail, Throw ApiError} Response :=
  if times.starts < times.ends then reschedule id times
  else Http.refuse Status.unprocessable "ends_before_start" "a booking ends after it starts"

def cancelled (id: Nat): {Sql Building, Fail, Throw ApiError} Response := match (cancel id).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.notFound "no_such_booking" "no booking has that number"

def listedOn (room: Nat) (day: Date): {Sql Building, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (roomById room).first.fetch with
    | None => Http.refuse Status.notFound "no_such_room" "no room has that number"
    | Some _ => Http.ok (onDay room day).fetch)

--| How many of the bookings start on each day, UTC's, for each room.
def tally (rooms: List Room) (bookings: List Booking): List Busy := rooms.flatMap (room =>
  let days := bookings.filter (booking => booking.room == room.id) |> .map (booking => booking.starts.date)
  days.toSet.toList.map (day =>
    { room = room.id, name = room.name, day, bookings = days.count (other => other == day) }))

--| Bookings per room per day. A group of the library's has one key, and SQL
--| text can't say which day a moment is on, so they are counted here.
def busy: {Sql Building, Fail, Throw ApiError} Response := Sql.transaction (() =>
  let rooms := roomsByName.fetch
  Http.ok (tally rooms Bookings.table.all.fetch))

def freeBetween (from to: Option Instant): {Sql Building, Fail, Throw ApiError} Response := match (from, to) with
  | (Some from, Some to) =>
    if from < to then Http.ok (free from to).fetch
    else Http.refuse Status.unprocessable "ends_before_start" "`to` is a moment after `from`"
  | _ => Http.refuse Status.badRequest "from_and_to" "say `from` and `to`, two moments such as 2026-12-24T09:00:00Z"

def dayHole (name: Text): Hole Date := (Hole.text name).refine "Date" Date.read (day => "${day}")
def momentHole (name: Text): Hole Instant := (Hole.text name).refine "Instant" Instant.read (moment => "${moment}")

def Paths.room: Path Nat := Path.from "rooms" |> .hole (Hole.nat "room")
def Paths.reserve: Path (Nat, Ask) := Paths.room |> .at "bookings" |> .body Ask
def Paths.move: Path (Nat, Times) := Path.from "bookings" |> .hole (Hole.nat "booking") |> .at "move" |> .body Times

def respond (request: Request): {Throw ApiError, Fail, Clock, Sql Building} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "rooms" |> .body NewRoom) roomAdded,
      Route.fixed Get (Path.from "rooms") (() => Http.ok roomsByName.fetch),
      Route.on Post (Path.from "people" |> .body NewPerson) personAdded,
      Route.on Post Paths.reserve ((room, ask) => booked room ask),
      Route.on Get (Paths.room |> .at "bookings" |> .hole (dayHole "day")) ((room, day) => listedOn room day),
      Route.on Delete (Path.from "bookings" |> .hole (Hole.nat "booking")) cancelled,
      Route.on Post Paths.move ((id, times) => moved id times),
      Route.fixed Get (Path.from "bookings" |> .at "per-day") (() => busy),
      Route.fixed Get (Path.from "bookings" |> .at "longest-standing") (() => Http.ok (longestStanding.fetch 1)),
      Route.on Get
        (Path.from "rooms" |> .at "free" |> .query (momentHole "from") |> .query (momentHole "to"))
        ((from, to) => freeBetween from to)
    ]
    request

type Settings = { database: Postgres.Settings, port: Nat }

--| The database from `ROOMS_DB_HOST`, `_PORT`, `_USER`, `_NAME` and
--| `_PASSWORD`, and the port to listen on from `ROOMS_PORT`.
def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "ROOMS_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "ROOMS_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail "ROOMS_PORT: expected a number up to 65535, got '${written}'"
  }

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.print "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          Http.serveWith (port := settings.port) (request => respond request))))))
