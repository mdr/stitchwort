-- The box office on the model, with no database.
namespace Theatre.Tests

import Std (Bool, Clock, Date, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Request, Response)
import Std.Http.Method (Delete)
import Std.Sql.Way (Kept, Reversed)
import Theatre.Service (OrderAsked, Paths, SeatAsked, ShowAsked, Theatre, freeSeats, mostTickets, respond, showsBetween)

def day: Date := Date.of 2026 12 27
def noon: Instant := Instant.at (Date.of 2026 12 25) 12 0 0

--| One show to come with three seats and at most two on an order, and one that has begun.
def theatre: Theatre := {
  shows = [
    { id = 1, title = "Hamlet", starts = Instant.at day 19 30 0, most = 2 },
    { id = 2, title = "Matinee", starts = Instant.at (Date.of 2026 12 25) 11 0 0, most = 4 }
  ],
  seats = [
    { id = 1, show = 1, row = "B", number = 1 },
    { id = 2, show = 1, row = "A", number = 2 },
    { id = 3, show = 1, row = "A", number = 1 },
    { id = 4, show = 2, row = "A", number = 1 },
    { id = 5, show = 2, row = "A", number = 2 }
  ],
  orders = [
    { id = 1, show = 2, customer = "ada", made = Instant.at (Date.of 2026 12 24) 9 0 0 },
    { id = 2, show = 1, customer = "bob", made = Instant.at (Date.of 2026 12 24) 9 0 0 }
  ],
  tickets = [{ id = 1, order = 1, seat = 4 }, { id = 2, order = 1, seat = 5 }, { id = 3, order = 2, seat = 1 }]
}

def order (show: Nat) (customer: Text) (seats: List (Text, Nat)): Request :=
  Http.Test.postText "/orders"
    "{\"show\":${show},\"customer\":\"${customer}\",\"seats\":[${Text.join (seats.map ((row, number) => "{\"row\":\"${row}\",\"number\":${number}}")) ','}]}"

--| The answers at noon to `requests` in turn, and the theatre afterwards.
def served (way: Sql.Way) (requests: List Request): (Theatre, List (Nat, Text)) := Sql.onModel theatre way (() =>
  Clock.fixed noon (() =>
    requests.map (request =>
      let response := Http.answer respond request
      (response.status.code, response.body.toText.getOr ""))))

def codes (requests: List Request): List Nat := (served Kept requests).snd.map .fst

test "an order takes its seats, and they can't be ordered again" := [Kept, Reversed].all (way =>
  let (after, answers) :=
    served way [order 1 "cy" [("A", 1), ("A", 2)], order 1 "di" [("A", 2)], Http.Test.get "/shows/1/free"]
  answers.map .fst == [201, 409, 200]
    ∧ (answers.map .snd).drop 2 == ["[]"]
    ∧ after.tickets.length == 5
    ∧ after.orders.length == 3)

test "an order that meets a taken seat leaves nothing" :=
  let (after, answers) := served Kept [order 1 "cy" [("A", 1), ("B", 1)]]
  answers.map .fst == [409] ∧ after == theatre

test "each refusal has its status" :=
  codes [
    order 9 "cy" [("A", 1)],
    order 1 "cy" [("C", 1)],
    order 1 "cy" [],
    order 1 "cy" [("A", 1), ("A", 1)],
    order 1 "cy" [("A", 1), ("A", 2), ("B", 1)],
    order 2 "cy" [("A", 1)]
  ]
    == [404, 404, 422, 422, 422, 409]

test "tickets come back, but not after the start" :=
  let (after, answers) := served Kept [
    Http.Test.request Delete "/orders/2" "".utf8,
    Http.Test.request Delete "/orders/2" "".utf8,
    Http.Test.request Delete "/orders/1" "".utf8,
    Http.Test.get "/shows/1/free"
  ]
  answers.map .fst == [204, 404, 409, 200]
    ∧ after.tickets.map .id == [1, 2]
    ∧ after.orders.map .id == [1]
    ∧ answers.drop 3 |> .map .snd
      == ["[{\"row\":\"A\",\"number\":1},{\"row\":\"A\",\"number\":2},{\"row\":\"B\",\"number\":1}]"]

test "a show is made with its seats" :=
  let show :=
    Http.Test.postText "/shows"
        "{\"title\":\"Lear\",\"starts\":\"2027-01-02T19:30:00Z\",\"most\":3,\"rows\":[{\"row\":\"A\",\"seats\":3},{\"row\":\"B\",\"seats\":2}]}"
  let (after, answers) := served Kept [show]
  answers.map .fst == [201] ∧ after.shows.length == 3 ∧ after.seats.length == 10

test "a row twice, no rows, no tickets and a row too long are refused" :=
  let show := (most: Nat) (rows: Text) =>
    Http.Test.postText "/shows"
      "{\"title\":\"Lear\",\"starts\":\"2027-01-02T19:30:00Z\",\"most\":${most},\"rows\":[${rows}]}"
  let a := "{\"row\":\"A\",\"seats\":3}"
  codes [show 3 "${a},${a}", show 3 "", show 0 a, show 3 "{\"row\":\"A\",\"seats\":101}"] == [422, 422, 422, 422]

test "shows by day, both ends included" :=
  (served Kept [Http.Test.get "/shows?from=2026-12-26&to=2026-12-27"]).snd
    == [(200, "[{\"id\":1,\"title\":\"Hamlet\",\"starts\":\"2026-12-27T19:30:00Z\",\"most\":2}]")]
    ∧ (showsBetween None None).run theatre |> .map .id == [2, 1]
    ∧ (showsBetween None (Some (Date.of 2026 12 26))).run theatre |> .map .id == [2]
    ∧ codes [Http.Test.get "/shows?from=soon", Http.Test.get "/shows?to=9999-12-31"] == [400, 200]

test "customers by tickets" :=
  (served Kept [Http.Test.get "/customers/most"]).snd
    == [(200, "[{\"customer\":\"ada\",\"tickets\":2},{\"customer\":\"bob\",\"tickets\":1}]")]

test "two orders at once for one seat: one gets it" :=
  let one := (request: Request) => () => Clock.fixed noon (() => (Http.answer respond request).status.code)
  (Sql.everyOrder one theatre [order 1 "cy" [("A", 1)], order 1 "di" [("A", 1)]]).all (after =>
    (after.answered.map .answer).sort == [201, 409])
