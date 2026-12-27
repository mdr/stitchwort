--| Booking meeting rooms: the tables, the queries, the handlers, the routes.
namespace Meeting.Service

import Meeting.Schema (Schema)
import Std (
  Bool,
  Clock,
  Date,
  Duration,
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
  Result,
  SafeNat,
  Sql,
  Text,
  Throw,
  byComputing,
  byDecision
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Post)
import Std.Sql.Clash (CheckFails, NoSuchRow)

@[json, json.digits]
type RoomId = new Nat

@[json, json.digits]
type BookingId = new Nat

@[json, json.digits]
type PersonId = new Nat

instance RoomId.stored: Sql.Stored RoomId := Sql.Stored.through .value RoomId (id => byComputing)
instance PersonId.stored: Sql.Stored PersonId := Sql.Stored.through .value PersonId (id => byComputing)

def RoomId.hole: Hole RoomId := (Hole.nat "room").as "RoomId" RoomId .value
def BookingId.hole: Hole BookingId := (Hole.nat "booking").as "BookingId" BookingId .value

@[sql]
type Room = { id: Nat, name: Text, seats: Nat }

--| A room is a person's from `starts` until just before `ends`. `cleaned` says
--| that there is time for cleaning before it and after it; bookings made
--| before there was such a rule have it `False`.
@[sql]
type Booking = {
  id: Nat,
  room: RoomId,
  person: PersonId,
  starts: Instant,
  ends: Instant,
  people: Nat,
  cleaned: Bool
}

type Office = { rooms: List Room, bookings: List Booking }

def Office.roomOf: Sql.Link Office Booking Room := Sql.link .bookings .room (to := .rooms) (key := .id)

def shortest: Duration := Duration.ofMinutes 15
def longest: Duration := Duration.ofHours 8

--| How long a room stays empty between two bookings, for cleaning.
def cleaning: Duration := Duration.ofMinutes 15

--| At least a quarter of an hour and at most eight hours.
def sensible (starts ends: Instant): Bool := starts.plus shortest ≤ ends && ends ≤ starts.plus longest

def Rooms.table: Sql.Table Office Room :=
  Sql.table .rooms (key := .id) |> .withMade .id |> .withUnique .name |> .referredToBy Office.roomOf

def Bookings.table: Sql.Table Office Booking :=
  Sql.table .bookings (key := .id)
    |> .withMade .id
    |> .refersBy Office.roomOf
    |> .withCheck "sensible_length" (booking => sensible booking.starts booking.ends)

def Tables.all: List Sql.Described := [Rooms.table.described, Bookings.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

--| The most bookings a person may have that are still to come.
def mostToCome: Nat := 3

def roomById (room: RoomId): Sql.Query Office Room := Rooms.table.all |> .whereIs .id room.value

def bookingById (id: BookingId): Sql.Query Office Booking := Bookings.table.all |> .whereIs .id id.value

--| The bookings that share a moment with the time from `starts` to `ends`.
def during (starts ends: Instant): Sql.Query Office Booking :=
  Bookings.table.all |> .where .starts (Sql.lessThan ends) |> .where .ends (Sql.moreThan starts)

def inRoom (room: RoomId) (starts ends: Instant): Sql.Query Office Booking := (during starts ends).whereIs .room room

--| Those of a room that leave no time for cleaning before or after.
def inTheWay (room: RoomId) (starts ends: Instant): Sql.Query Office Booking :=
  inRoom room (starts.minus cleaning) (ends.plus cleaning)

--| The bookings of a person that begin after `now`.
def toCome (person: PersonId) (now: Instant): Sql.Query Office Booking :=
  Bookings.table.all |> .whereIs .person person |> .where .starts (Sql.moreThan now)

--| The same two without one booking: the one that is to move.
def othersInRoom (id: BookingId) (room: RoomId) (starts ends: Instant): Sql.Query Office Booking :=
  (inRoom room starts ends).whereThat ((Sql.is id.value).on .id).not

def othersInTheWay (id: BookingId) (room: RoomId) (starts ends: Instant): Sql.Query Office Booking :=
  othersInRoom id room (starts.minus cleaning) (ends.plus cleaning)

def othersToCome (id: BookingId) (person: PersonId) (now: Instant): Sql.Query Office Booking :=
  (toCome person now).whereThat ((Sql.is id.value).on .id).not

def freeRooms (starts ends: Instant) (people: Nat): Sql.Ordered Office Room Room :=
  Rooms.table.all
    |> .where .seats (Sql.atLeast people)
    |> .whereNone (during (starts.minus cleaning) (ends.plus cleaning)) Office.roomOf.fromTarget
    |> .orderBy .id

def onDay (room: RoomId) (day: Date): Sql.Ordered Office Booking Booking :=
  inRoom room (Instant.at day 0 0 0) (Instant.at (day.addDays 1) 0 0 0) |> .orderBy .starts

@[json]
type Asked = {
  room: RoomId,
  person: PersonId,
  @[json.name "from"] starts: Instant,
  @[json.name "to"] ends: Instant,
  people: SafeNat
}

--| Another time, or another room, or both.
@[json]
type Moving = {
  room: RoomId,
  @[json.name "from"] starts: Instant,
  @[json.name "to"] ends: Instant
}

@[json]
type BookingView = {
  id: BookingId,
  room: RoomId,
  person: PersonId,
  @[json.name "from"] starts: Instant,
  @[json.name "to"] ends: Instant,
  people: SafeNat
}

def Asked.row (asked: Asked) (id: Nat): Booking := {
  id,
  room = asked.room,
  person = asked.person,
  starts = asked.starts,
  ends = asked.ends,
  people = asked.people.toNat,
  cleaned = True
}

def adding (asked: Asked): Sql.Add Office := Bookings.table.add asked.row

def moving (id: BookingId) (to: Moving): Sql.Write Office :=
  Bookings.table.setExisting
    [Sql.to .room to.room, Sql.to .starts to.starts, Sql.to .ends to.ends, Sql.to .cleaned True] .id
    (Sql.is id.value)

def removing (id: BookingId): Sql.Write Office := Bookings.table.deleteExisting .id (Sql.is id.value)

--| Why a write was refused, for the client.
def refused (clash: Sql.Clash): {Throw ApiError} Response := match clash with
  | CheckFails _ _ =>
    Http.refuse Status.unprocessable "bad_length" "a booking has at least 15 minutes and at most 8 hours"
  | NoSuchRow _ => Http.refuse Status.notFound "no_such_booking" "no booking has that number"
  | _ => Http.refuse Status.conflict "not_saved" "the booking could not be saved"

def booked (asked: Asked): {Clock, Sql Office, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    match (roomById asked.room).first.fetch with
      | None => Http.refuse Status.notFound "no_such_room" "no room has that number"
      | Some room =>
        if room.seats < asked.people.toNat then
          Http.refuse Status.unprocessable "too_many_people" "the room has too few seats"
        if (inTheWay asked.room asked.starts asked.ends).any.fetch then
          Http.refuse Status.conflict "room_taken" "the room is booked then"
        if (toCome asked.person now).total Sql.count |> .fetch ≥ mostToCome then
          Http.refuse Status.conflict "too_many_bookings" "that person has 3 bookings to come"
        match (adding asked).save with
          | Ok id => Http.created (BookingId id)
          | Err clash => refused clash)

--| Neither the booking itself nor its old time is in its way.
def moved (id: BookingId) (to: Moving): {Clock, Sql Office, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    match (bookingById id).first.fetch with
      | None => Http.refuse Status.notFound "no_such_booking" "no booking has that number"
      | Some booking =>
        match (roomById to.room).first.fetch with
          | None => Http.refuse Status.notFound "no_such_room" "no room has that number"
          | Some room =>
            if room.seats < booking.people then
              Http.refuse Status.unprocessable "too_many_people" "the room has too few seats"
            if (othersInTheWay id to.room to.starts to.ends).any.fetch then
              Http.refuse Status.conflict "room_taken" "the room is booked then"
            if (othersToCome id booking.person now).total Sql.count |> .fetch ≥ mostToCome then
              Http.refuse Status.conflict "too_many_bookings" "that person has 3 bookings to come"
            match (moving id to).save with
              | Ok _ => Http.noContent
              | Err clash => refused clash)

def cancelled (id: BookingId): {Sql Office, Fail, Throw ApiError} Response := match (removing id).save with
  | Ok _ => Http.noContent
  | Err clash => refused clash

def Booking.view (booking: Booking): {Fail} BookingView := {
  id = BookingId booking.id,
  room = booking.room,
  person = booking.person,
  starts = booking.starts,
  ends = booking.ends,
  people = (SafeNat.ofNat booking.people).orFail "a booking for more people than JSON can count"
}

--| A query parameter that must be there: a 400 without it.
def needed (name: Text) (given: Option a): {Throw ApiError} a := match given with
  | Some value => value
  | None => Http.refuse Status.badRequest "missing_query" "${name}: must be given"

def listed (room: RoomId) (day: Option Date): {Sql Office, Fail, Throw ApiError} Response :=
  let day := needed "day" day
  if !(roomById room).any.fetch then Http.refuse Status.notFound "no_such_room" "no room has that number"
  Http.ok ((onDay room day).fetch.map (booking => booking.view))

@[json]
type RoomView = { id: RoomId, name: Text, seats: SafeNat }

def Room.view (room: Room): {Fail} RoomView := {
  id = RoomId room.id,
  name = room.name,
  seats = (SafeNat.ofNat room.seats).orFail "a room with more seats than JSON can count"
}

type Wanted = {
  starts: Option Instant,
  ends: Option Instant,
  people: Option Nat
}

def free (wanted: Wanted): {Sql Office, Fail, Throw ApiError} Response :=
  let starts := needed "from" wanted.starts
  let ends := needed "to" wanted.ends
  if !sensible starts ends then
    Http.refuse Status.unprocessable "bad_length" "a booking has at least 15 minutes and at most 8 hours"
  Http.ok ((freeRooms starts ends (needed "people" wanted.people)).fetch.map (room => room.view))

def Paths.booking: Path BookingId := Path.from "bookings" |> .hole BookingId.hole
def Paths.day: Path (RoomId, Option Date) :=
  Path.from "rooms" |> .hole RoomId.hole |> .at "bookings" |> .query (Hole.date "day")
def Paths.free: Path Wanted :=
  Path.of (starts ends people => { starts, ends, people })
    |> .at "rooms"
    |> .at "free"
    |> .query .starts (Hole.instant "from")
    |> .query .ends (Hole.instant "to")
    |> .query .people (Hole.nat "people")
    |> .path

def respond (request: Request): {Clock, Sql Office, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "bookings" |> .body Asked) booked,
      Route.on Post (Paths.booking |> .at "move" |> .body Moving) ((id, to) => moved id to),
      Route.on Delete Paths.booking cancelled,
      Route.on Get Paths.day ((room, day) => listed room day),
      Route.on Get Paths.free free
    ]
    request

--| The booking's room, if it has the seats.
def roomFor (booking: Booking): Sql.Query Office Room :=
  (roomById booking.room).where .seats (Sql.atLeast booking.people)

--| What is wrong with a booking that is there already, in words.
def Booking.faults (booking: Booking) (now: Instant): {Sql Office, Fail} List Text :=
  let others :=
    if booking.cleaned then othersInTheWay (BookingId booking.id) booking.room booking.starts booking.ends
    else othersInRoom (BookingId booking.id) booking.room booking.starts booking.ends
  let overlap := if others.any.fetch then ["booking ${booking.id} overlaps another"] else []
  let seats := if (roomFor booking).any.fetch then [] else ["booking ${booking.id} has too few seats"]
  let many :=
    if (toCome booking.person now).total Sql.count |> .fetch > mostToCome then
      ["person ${booking.person.value} has more than 3 bookings to come"]
    else []
  [..overlap, ..seats, ..many]

--| Everything there that breaks a rule: `main` asks before it serves.
def faults (): {Clock, Sql Office, Fail} List Text :=
  let now := Clock.now ()
  Bookings.table.all.fetch.flatMap (booking => booking.faults now)

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let written := Env.getOr "MEETING_PORT" "8080"
        let port := (written.toNat.filter (n => n ≤ 65535)).orFail "MEETING_PORT: not a port: '${written}'"
        Sql.overPostgres
          (Postgres.Settings.fromEnv "MEETING_DB")
          Schema.current
          (tables := Tables.all)
          (notes := noted)
          (() =>
            let wrong := faults ()
            if !wrong.isEmpty then Fail.fail "these bookings break a rule, put them right first: ${wrong.joinWith "; "}"
            Http.serveWith (port := port) (request => respond request))))))
