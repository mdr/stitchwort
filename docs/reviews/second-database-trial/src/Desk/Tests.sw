-- The service on the model: no database, no network.
namespace Desk.Tests
import Desk (Building)
import Desk.Service (Ask, Paths, NewPerson, NewRoom, respond)
import Std (Clock, Date, Duration, Fail, Http, Instant, Nat, SafeNat, Sql, Text)
import Std.Http.Method (Delete, Post)
import Std.Sql.Way (Kept, Reversed)

def day: Date := Date.of 2026 12 24
def at (hour minute: Nat): Instant := (Instant.at day 0 0 0).plus (Duration.ofSeconds (hour * 3600 + minute * 60))

def building: Building := {
  rooms = [
    { id = 1, name = "Oak", seats = 8, floor = 0 },
    { id = 2, name = "Ash", seats = 4, floor = 1 },
    { id = 3, name = "Elm", seats = 20, floor = 2 }
  ],
  people = [{ id = 1, email = "ada@example.org" }, { id = 2, email = "bob@example.org" }],
  bookings = [
    { id = 1, room = 1, person = 1, starts = at 9 0, ends = at 10 0, note = None, made = at 8 0 },
    { id = 2, room = 1, person = 2, starts = at 10 0, ends = at 11 0, note = Some "projector", made = at 7 0 },
    {
      id = 3,
      room = 2,
      person = 2,
      starts = at 23 30,
      ends = (at 23 30).plus (Duration.ofSeconds 3600),
      note = None,
      made = at 8 30
    }
  ]
}

def served (way: Sql.Way) (requests: List Http.Request): (Building, List (Nat, Text)) := Sql.onModel building way (() =>
  Clock.fixed (at 12 0) (() =>
    requests.map (request =>
      let response := Http.answer respond request
      (response.status.code, response.body.toText.getOr ""))))

def statuses (requests: List Http.Request): List Nat := (served Kept requests).snd.map .fst
def answers (requests: List Http.Request): List Text := (served Kept requests).snd.map .snd

def ask (room: Nat) (person: SafeNat) (from to: Instant): {Fail} Http.Request :=
  Http.Test.to Post Paths.reserve (room, { person, starts = from, ends = to, note = None })

test "a room is booked up to the next booking and from the last, and not across one" :=
  statuses [
    ask 1 1 (at 8 0) (at 9 0),
    ask 1 1 (at 11 0) (at 12 0),
    ask 1 1 (at 9 30) (at 9 45),
    ask 1 1 (at 8 59) (at 11 1)
  ]
    == [201, 201, 409, 409]

test "no such room, no such person, ends before it starts, ends as it starts" :=
  statuses [ask 9 1 (at 8 0) (at 9 0), ask 1 9 (at 8 0) (at 9 0), ask 1 1 (at 9 0) (at 8 0), ask 1 1 (at 8 0) (at 8 0)]
    == [404, 422, 422, 422]

test "a cancelled booking is gone, and its time free" :=
  let cancel := Http.Test.request Delete "/bookings/1" "".utf8
  statuses [cancel, cancel, ask 1 2 (at 9 0) (at 10 0)] == [204, 404, 201]

test "names and emails are unique" :=
  statuses [
    Http.Test.post "/rooms" ({ name = "Oak", seats = 2, floor = 0 }: NewRoom),
    Http.Test.post "/rooms" ({ name = "Fir", seats = 2, floor = 0 }: NewRoom),
    Http.Test.post "/people" ({ email = "ada@example.org" }: NewPerson)
  ]
    == [409, 201, 409]

test "a booking over midnight is on both days" :=
  answers [
    Http.Test.get "/rooms/2/bookings/2026-12-24",
    Http.Test.get "/rooms/2/bookings/2026-12-25",
    Http.Test.get "/rooms/1/bookings/2026-12-25"
  ]
    == ["[{\"id\":3,\"room\":2,\"person\":2,\"starts\":\"2026-12-24T23:30:00Z\",\"ends\":\"2026-12-25T00:30:00Z\",\"made\":\"2026-12-24T08:30:00Z\"}]",
      "[{\"id\":3,\"room\":2,\"person\":2,\"starts\":\"2026-12-24T23:30:00Z\",\"ends\":\"2026-12-25T00:30:00Z\",\"made\":\"2026-12-24T08:30:00Z\"}]",
      "[]"]

test "bookings a day, rooms free, and the longest standing" :=
  let requests := [
    Http.Test.get "/bookings/per-day",
    Http.Test.get "/rooms/free?from=2026-12-24T09:30:00Z&to=2026-12-24T09:40:00Z",
    Http.Test.get "/bookings/longest-standing"
  ]
  let expected := [
    (
      200,
      "[{\"room\":2,\"name\":\"Ash\",\"day\":\"2026-12-24\",\"bookings\":1},{\"room\":1,\"name\":\"Oak\",\"day\":\"2026-12-24\",\"bookings\":2}]"
    ),
    (200, "[{\"id\":2,\"name\":\"Ash\",\"seats\":4,\"floor\":1},{\"id\":3,\"name\":\"Elm\",\"seats\":20,\"floor\":2}]"),
    (
      200,
      "[{\"room\":1,\"booking\":2,\"made\":\"2026-12-24T07:00:00Z\"},{\"room\":2,\"booking\":3,\"made\":\"2026-12-24T08:30:00Z\"}]"
    )
  ]
  (served Kept requests).snd == expected ∧ (served Reversed requests).snd == expected

def shift (id: Nat) (starts ends: Instant): {Fail} Http.Request := Http.Test.to Post Paths.move (id, { starts, ends })

test "a booking moves over its own old time, and not over another's" :=
  statuses [
    shift 1 (at 8 30) (at 9 30),
    shift 1 (at 9 30) (at 10 30),
    shift 9 (at 8 0) (at 9 0),
    shift 1 (at 9 0) (at 9 0)
  ]
    == [204, 409, 404, 422]
