-- What the database holds, its tables, and the queries and writes on them.
namespace Desk
import Std (Date, Instant, List, Nat, Option, Sql, Text, byDecision)
import Desk.Schema (Schema)

@[json, sql]
type Room = {
  @[json.digits] id: Nat,
  name: Text,
  @[json.digits] seats: Nat,
  @[json.digits] floor: Nat
}

@[sql]
type Person = { id: Nat, email: Text }

--| A room, taken by a person from `starts` until just before `ends`.
@[json, sql]
type Booking = {
  @[json.digits] id: Nat,
  @[json.digits] room: Nat,
  @[json.digits] person: Nat,
  starts: Instant,
  ends: Instant,
  note: Option Text,
  made: Instant
}

--| Everything the building's database holds: the model of it.
type Building = {
  rooms: List Room,
  people: List Person,
  bookings: List Booking
}

def Building.roomOf: Sql.Link Building Booking Room := Sql.link .bookings .room (to := .rooms) (key := .id)

def Building.personOf: Sql.Link Building Booking Person := Sql.link .bookings .person (to := .people) (key := .id)

def Rooms.table: Sql.Table Building Room :=
  Sql.table .rooms (key := .id) |> .withMade .id |> .withUnique .name |> .referredToBy Building.roomOf

def People.table: Sql.Table Building Person :=
  Sql.table .people (key := .id) |> .withMade .id |> .withUnique .email |> .referredToBy Building.personOf

def Bookings.table: Sql.Table Building Booking :=
  Sql.table .bookings (key := .id) |> .withMade .id |> .refersBy Building.roomOf |> .refersBy Building.personOf

theorem roomsFit: Rooms.table.faults Schema.current = [] := byDecision
theorem peopleFit: People.table.faults Schema.current = [] := byDecision
theorem bookingsFit: Bookings.table.faults Schema.current = [] := byDecision

def Tables.all: List Sql.Described := [Rooms.table.described, People.table.described, Bookings.table.described]

def roomById (id: Nat): Sql.Query Building Room := Rooms.table.all |> .whereIs (.id) id

def roomsByName: Sql.Ordered Building Room Room := Rooms.table.all |> .ordered (Sql.the (.name)).byCodePoint.ascending

--| The bookings that share a moment with the time from `starts` to `ends`:
--| those that start before it ends and end after it starts.
def during (starts ends: Instant): Sql.Query Building Booking :=
  Bookings.table.all |> .where (.starts) (Sql.atLeast ends).not |> .where (.ends) (Sql.atMost starts).not

def inTheWay (room: Nat) (starts ends: Instant): Sql.Query Building Booking :=
  during starts ends |> .whereIs (.room) room

--| A room's bookings that touch a day, UTC's, the earliest first.
def onDay (room: Nat) (day: Date): Sql.Ordered Building Booking Booking :=
  inTheWay room (Instant.at day 0 0 0) (Instant.at (day.addDays 1) 0 0 0) |> .orderBy (.starts)

--| The rooms no booking takes between two moments.
def free (starts ends: Instant): Sql.Ordered Building Room Room :=
  Rooms.table.all.whereNone (during starts ends) Building.roomOf.fromTarget
    |> .ordered (Sql.the (.name)).byCodePoint.ascending

@[json]
type Standing = {
  @[json.digits] room: Nat,
  @[json.digits] booking: Nat,
  made: Instant
}

--| Each room's bookings that were made first, as many as asked for.
def longestStandingText: Sql.Checked Schema.current Nat Standing := {
  written = Sql.written "with ranked as (select room, id as booking, made, row_number() over (partition by room order by made, id) as place from bookings) select room, booking, made from ranked where place <= $1 order by room"
    (Sql.Shape.of (room booking made => { room, booking, made })
      |> .column "room" .room
      |> .column "booking" .booking
      |> .column "made" .made),
  fits = byDecision
}

--| What the text means: a booking stands among its room's first `places` when
--| fewer than that were made before it, the lower number first of two made at
--| one moment. Nothing checks this against the text.
def longestStanding: Sql.Meant Schema.current Building Nat Standing :=
  longestStandingText.meaning (places way building =>
    let before := (a b: Booking) => a.room == b.room && (a.made < b.made || (a.made == b.made && a.id < b.id))
    (way.arrange building.bookings).filter (booking => building.bookings.count (other => before other booking) < places)
      |> .map (booking => ({ room = booking.room, booking = booking.id, made = booking.made }: Standing))
      |> .sortOn .room)

def newRoom (name: Text) (seats floor: Nat): Sql.Add Building := Rooms.table.add (id => { id, name, seats, floor })
def newPerson (email: Text): Sql.Add Building := People.table.add (id => { id, email })

def book (room person: Nat) (starts ends: Instant) (note: Option Text) (made: Instant): Sql.Add Building :=
  Bookings.table.add (id => { id, room, person, starts, ends, note, made })

def cancel (id: Nat): Sql.Write Building := Bookings.table.deleteExisting (.id) (Sql.is id)

def bookingById (id: Nat): Sql.Query Building Booking := Bookings.table.all |> .whereIs (.id) id

--| What stops booking `id`, of `room`, from moving: any booking in the way
--| but itself.
def inTheWayOf (id room: Nat) (starts ends: Instant): Sql.Query Building Booking :=
  inTheWay room starts ends |> .where (.id) (Sql.is id).not

def move (id: Nat) (starts ends: Instant): Sql.Write Building :=
  Bookings.table.set [Sql.to (.starts) starts, Sql.to (.ends) ends] (.id) (Sql.is id)
