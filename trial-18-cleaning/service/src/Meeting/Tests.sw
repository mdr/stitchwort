--| The service on the model: every route, and every refusal.
namespace Meeting.Tests

import Meeting.Service (faults, Asked, Booking, BookingId, Moving, Office, Paths, PersonId, RoomId, respond)
import Std (Bool, Clock, Date, Duration, Fail, Http, Instant, List, Nat, Option, SafeNat, Sql, Text)
import Std.Http (Path, Request)
import Std.Http.Method (Delete, Get, Post)
import Std.Sql.Way (Kept, Reversed)

def at (hour minute: Nat): {Fail} Instant :=
  (Instant.ofParts (Date.of 2026 12 28) hour minute 0 0).orFail "no such time"

def booking (id room person: Nat) (starts ends: Instant) (people: Nat): Booking :=
  { id, room = RoomId room, person = PersonId person, starts, ends, people, cleaned = False }

--| Two rooms, of 4 and 10 seats. Ada (7) has the small one from 10 to 11.
def office: {Fail} Office := {
  rooms = [{ id = 1, name = "small", seats = 4 }, { id = 2, name = "large", seats = 10 }],
  bookings = [booking 1 1 7 (at 10 0) (at 11 0) 3]
}

--| The answers in turn, all asked at eight o'clock, and the office afterwards.
def served (way: Sql.Way) (office: Office) (requests: List Request): {Fail} (Office, List (Nat, Text)) :=
  let eight := at 8 0
  Sql.onModel office way (() =>
    Clock.fixed eight (() =>
      requests.map (request =>
        let response := Http.answer respond request
        (response.status.code, response.body.toText.getOr ""))))

def statuses (requests: List Request): {Fail} List Nat := (served Kept office requests).snd.map .fst

def book (room person: Nat) (starts ends: Instant) (people: SafeNat): Request :=
  Http.Test.post "/bookings" ({ room = RoomId room, person = PersonId person, starts, ends, people }: Asked)

def move (id room: Nat) (starts ends: Instant): {Fail} Request :=
  Http.Test.to Post (Paths.booking |> .at "move" |> .body Moving) (BookingId id, { room = RoomId room, starts, ends })

test "a quarter of an hour stays free on both sides of a booking" :=
  statuses [
    book 1 8 (at 11 0) (at 12 0) 2,
    book 1 8 (at 11 14) (at 12 0) 2,
    book 1 8 (at 11 15) (at 12 0) 2,
    book 1 8 (at 9 0) (at 9 46) 2,
    book 1 8 (at 9 0) (at 9 45) 2
  ]
    == [409, 409, 201, 409, 201]

test "a room's day lists a booking that ends at midnight on that day alone" :=
  let late := { office | bookings = [booking 1 1 7 (at 23 0) ((at 23 0).plus (Duration.ofHours 1)) 3] }
  let ask := [Http.Test.get "/rooms/1/bookings?day=2026-12-28", Http.Test.get "/rooms/1/bookings?day=2026-12-29"]
  (served Kept late ask).snd.map (answer => answer.snd == "[]") == [False, True]

test "an overlap is refused, on either side, inside and around; another room is free" :=
  statuses [
    book 1 8 (at 10 30) (at 11 30) 2,
    book 1 8 (at 9 30) (at 10 15) 2,
    book 1 8 (at 10 15) (at 10 45) 2,
    book 1 8 (at 9 0) (at 12 0) 2,
    book 2 8 (at 9 0) (at 12 0) 2
  ]
    == [409, 409, 409, 409, 201]

test "a quarter of an hour to eight hours" :=
  statuses [
    book 2 8 (at 12 0) (at 12 14) 2,
    book 2 8 (at 12 0) (at 12 0) 2,
    book 2 8 (at 13 0) (at 12 0) 2,
    book 2 8 (at 9 0) (at 17 1) 2,
    book 2 8 (at 9 0) (at 17 0) 2,
    book 2 8 (at 17 15) (at 17 30) 2
  ]
    == [422, 422, 422, 422, 201, 201]

test "as many people as seats" :=
  statuses [book 1 8 (at 12 0) (at 13 0) 5, book 1 8 (at 12 0) (at 13 0) 4] == [422, 201]

test "three to come, and no fourth; one that has begun doesn't count" :=
  statuses [
    book 2 7 (at 7 0) (at 9 0) 1,
    book 2 7 (at 12 0) (at 13 0) 1,
    book 2 7 (at 13 15) (at 14 15) 1,
    book 2 7 (at 14 30) (at 15 0) 1,
    book 2 8 (at 14 30) (at 15 0) 1
  ]
    == [201, 201, 201, 409, 201]

test "a booking may move into its own old time, to another room, and nowhere it doesn't fit" :=
  statuses [
    move 1 1 (at 10 30) (at 11 30),
    move 1 2 (at 10 30) (at 11 30),
    move 1 3 (at 10 30) (at 11 30),
    move 9 1 (at 10 30) (at 11 30),
    move 1 2 (at 10 30) (at 10 31)
  ]
    == [204, 204, 404, 404, 422]

test "what the move leaves" :=
  (served Kept office [move 1 2 (at 10 30) (at 11 30)]).fst.bookings == [{ booking 1 2 7 (at 10 30) (at 11 30) 3 | cleaned = True }]

test "a booking is cancelled once" :=
  statuses [Http.Test.to Delete Paths.booking (BookingId 1), Http.Test.to Delete Paths.booking (BookingId 1)]
    == [204, 404]

test "a refusal's code says which rule" :=
  let codes :=
    (served Kept office [
          book 1 8 (at 10 30) (at 11 30) 2,
          book 1 8 (at 12 0) (at 13 0) 5,
          book 3 8 (at 12 0) (at 13 0) 1,
          book 1 8 (at 12 0) (at 12 1) 1
        ]).snd.map .snd
  codes.map (body =>
    ["room_taken", "too_many_people", "no_such_room", "bad_length"].filter (word => body.contains word))
    == [["room_taken"], ["too_many_people"], ["no_such_room"], ["bad_length"]]

test "a room's day" :=
  let ask := [Http.Test.get "/rooms/1/bookings?day=2026-12-28", Http.Test.get "/rooms/1/bookings?day=2026-12-29"]
  (served Kept office ask).snd
    == [
      (
        200,
        "[{\"id\":1,\"room\":1,\"person\":7,\"from\":\"2026-12-28T10:00:00Z\",\"to\":\"2026-12-28T11:00:00Z\",\"people\":3}]"
      ),
      (200, "[]")
    ]

test "the rooms free, large enough" :=
  let ask := (people: Nat) (starts ends: Instant) =>
    Http.Test.to Get Paths.free { starts = Some starts, ends = Some ends, people = Some people }
  let names :=
    (served Reversed office [
          ask 2 (at 10 30) (at 11 0),
          ask 2 (at 11 15) (at 12 0),
          ask 5 (at 11 0) (at 12 0),
          ask 11 (at 11 0) (at 12 0)
        ]).snd.map .snd
  names.map (body => ["small", "large"].filter (word => body.contains word))
    == [["large"], ["small", "large"], ["large"], []]

test "a day or a time left out is a 400" :=
  statuses [Http.Test.get "/rooms/1/bookings", Http.Test.get "/rooms/free?people=2"] == [400, 400]

--| What `main` would say of an office at eight o'clock.
def faultsOf (office: Office): {Fail} List Text :=
  let eight := at 8 0
  (Sql.onModel office Kept (() => Clock.fixed eight (() => faults ()))).snd

test "a sound office has no faults; an overlap and a full room are named" :=
  faultsOf office == []
    ∧ faultsOf { office | bookings = [booking 1 1 7 (at 10 0) (at 11 0) 3, booking 2 1 8 (at 10 30) (at 11 30) 5] }
      == ["booking 1 overlaps another", "booking 2 overlaps another", "booking 2 has too few seats"]

test "two old bookings without a gap are no fault; an old and a new one are" :=
  let old := booking 1 1 7 (at 10 0) (at 11 0) 3
  let next := booking 2 1 8 (at 11 0) (at 12 0) 3
  faultsOf { office | bookings = [old, next] } == []
    ∧ faultsOf { office | bookings = [old, { next | cleaned = True }] } == ["booking 2 overlaps another"]
