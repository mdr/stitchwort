namespace Gym.Tests
-- The service, the worker and the desk on a database in memory and a pretend Mollie.
import Std (Clock, Crypto, Date, Duration, Fail, Http, Instant, Json, List, Nat, Option, Result, Secret, Sql, Text)
import Std.Http (Client, Origin, Request, Response, Status, Unanswered)
import Std.Http.Method (Delete)
import Std.Sql.Way (Kept)
import Gym.Api (Ask, Booked, Calls, Paths, Standing, ToPay)
import Gym.Data (..)
import Gym.Desk (Desk)
import Gym.Mollie (Payment, Shop, Word)
import Gym.Service (respond)
import Gym.Worker (round)

def noon: Instant := Instant.at (Date.of 2027 1 10) 12 0 0

def person (id: Nat) (name: Text) (role: Role): Person := { id, name, role, hash = Crypto.sha256Hex "${name}-token" }

def booking (id member: Nat) (standing: Standing): Booking :=
  { placeHeld (class := 1) member (cents := 1250) noon id | standing, payment = Some "tr_${id}" }

--| One class with two places, one of them paid by Bob.
def gym: Gym := {
  people = [person 1 "ada" Member, person 2 "bob" Member, person 3 "cy" Staff],
  classes = [{ id = 1, name = "Bouldering", starts = noon.plus (Duration.ofHours 7), places = 2, cents = 1250 }],
  bookings = [booking 1 (member := 2) Standing.Paid]
}

def shop: Shop := {
  api = Origin.of "http://mollie.internal/v2",
  back = "https://gym.example/thanks",
  hook = "https://gym.example/payments/hook"
}

--| A payment as https://docs.mollie.com/reference/create-payment shows it, with our reference.
def shownPayment (booking: Nat) (status: Text): Text :=
  "{\"resource\":\"payment\",\"id\":\"tr_${booking}\",\"mode\":\"live\",\"amount\":{\"value\":\"12.50\",\"currency\":\"EUR\"},\"description\":\"Order #12345\",\"redirectUrl\":\"https://webshop.example.org/order/12345/\",\"metadata\":\"gym-booking-${booking}\",\"profileId\":\"pfl_QkEhN94Ba\",\"status\":\"${status}\",\"isCancelable\":false,\"createdAt\":\"2024-03-20T09:13:37+00:00\",\"_links\":{\"checkout\":{\"href\":\"https://www.mollie.com/checkout/${booking}\",\"type\":\"text/html\"}}}"

--| A refusal as https://docs.mollie.com/reference/rate-limiting shows it.
def tooMany: Response :=
  (Response.ofText
        (Status.of 429)
        "application/json"
        "{\"status\":429,\"title\":\"Too Many Requests\",\"detail\":\"You have exceeded the rate limit. Please slow down your requests.\"}").withHeader
      "retry-after" "1"

--| Mollie answers every call with a payment for `booking` that stands so.
def saying (booking: Nat) (status: Text): Client.Answers := _ _ =>
  Ok (Http.okText "application/json" (shownPayment booking status))

def silent: Client.Answers := _ _ => Err (Unanswered.NoAnswer "hung up")

def as (name: Text) (request: Request): {Fail} Request :=
  Http.Test.withHeader request "authorization" "Bearer ${name}-token"

--| What the service answers a request, while Mollie answers it so.
def ask (now: Instant) (answers: Client.Answers) (request: Request) (): {Sql Gym} Response :=
  Clock.fixed now (() => Client.given answers (() => Http.answer (respond shop) request))

def after (gym: Gym) (answers: Client.Answers) (request: Request): (Gym, Response) :=
  Sql.onModel gym Kept (ask noon answers request)

def book (name: Text): {Fail} Request := as name (Http.Test.postText "/classes/1/bookings" "")

def cancel (name: Text) (id: Nat): {Fail} Request := as name (Http.Test.to Delete Calls.cancel.path id)

def hook (id: Nat): {Fail} Request :=
  Http.Test.withHeader
    (Http.Test.postText "/payments/hook" "id=tr_${id}")
    "content-type"
    "application/x-www-form-urlencoded"

test "Mollie's payment reads as ours, with a time and other keys left" :=
  let read: Result Payment Json.Error := Json.decodeText (shownPayment 7 "open")
  read.map .status |> .toOption == Some Word.Open ∧ read.map .booking |> .toOption == Some (Some 7)

test "a booking holds a place and answers where to pay" :=
  let (left, answer) := after gym (saying 2 "open") (book "ada")
  answer.status.code == 201
    ∧ (answer.json ToPay).map .pay |> .toOption == Some "https://www.mollie.com/checkout/2"
    ∧ left.bookings.map .standing == [Held, Standing.Paid]

test "Mollie hangs up: the place is held, and asking again gives the same booking" :=
  let (held, first) := after gym silent (book "ada")
  let (left, second) := after held (saying 2 "open") (book "ada")
  (first.status.code, second.status.code) == (503, 201) ∧ left.bookings.length == 2

test "the last place, asked for by two at once: one gets it, in every order" :=
  let asks := [book "ada", book "cy"]
  (Sql.everyOrder (ask noon silent) gym asks).all (after =>
    (after.answered.map (.answer.status.code)).sort == [409, 503] ∧ after.now.bookings.length == 2)

--| The gym with a place held by Ada, booking 2.
def adaHolds: Gym := { gym | bookings = [booking 2 (member := 1) Held, ..gym.bookings] }

def standings (gym: Gym): List (Nat, Standing) := gym.bookings.map (booking => (booking.id, booking.standing))

test "the hook: Mollie's word is what counts" :=
  let ends := ["paid", "failed", "expired", "canceled", "open", "under_review"].map (word =>
    (after adaHolds (saying 2 word) (hook 2)).fst.bookings.head.map .standing)
  ends == [Some Standing.Paid, Some Released, Some Released, Some Released, Some Held, Some Held]

test "a word that Mollie's page doesn't list is kept" :=
  (after adaHolds (saying 2 "under_review") (hook 2)).fst.bookings.head.map .said
    == Some (Some (Word.Other "under_review"))

test "the hook twice is the hook once, and one Mollie doesn't know changes nothing" :=
  let once := (after adaHolds (saying 2 "paid") (hook 2)).fst
  let unknown: Client.Answers := _ _ => Ok (Response.empty Status.notFound)
  let (left, answer) := after adaHolds unknown (hook 9)
  (after once (saying 2 "paid") (hook 2)).fst == once ∧ left == adaHolds ∧ answer.status.code == 200

test "a member cancels their own booking, and staff anybody's" :=
  let codes :=
    [cancel "bob" 2, cancel "ada" 2, cancel "cy" 2].map (request => (after adaHolds silent request).snd.status.code)
  codes == [404, 200, 200] ∧ (after adaHolds silent (cancel "bob" 1)).fst |> standings == [(2, Held), (1, Refunding)]

test "the lists: your own, everybody's for staff, and nothing without a token" :=
  let all := (name: Text) => (after adaHolds silent (as name (Http.Test.get "/bookings"))).snd
  let mine := (after adaHolds silent (as "ada" (Http.Test.get "/members/me/bookings"))).snd
  (mine.json (List Booked)).map (.map .id) |> .toOption == Some [2]
    ∧ (all "ada").status.code == 403
    ∧ ((all "cy").json (List Booked)).map (.map .id) |> .toOption == Some [2, 1]
    ∧ (after adaHolds silent (Http.Test.get "/members/me/bookings")).snd.status.code == 401

test "classes from a day, a page at a time" :=
  let many := { gym |
    classes = (1 ..= 45).map (id =>
      { id, name = "class ${id}", starts = noon.plus (Duration.ofHours (id / 2)), places = 2, cents = 1250 })
  }
  let ask: Ask := { from = Some (Date.of 2027 1 11), after = None }
  ask.listed.pages many 20 9 |> .map .length == [20, 2]
    ∧ (after many silent (Http.Test.get "/classes?from=2027-01-11")).snd.status.code == 200

--| One round of the worker at `now`: the gym afterwards, and the log.
def worked (now: Instant) (answers: Client.Answers) (gym: Gym): (Gym, Result (List Text) Text) :=
  Sql.onModel gym Kept (() => Clock.fixed now (() => Fail.toResult (() => Client.given answers (() => round shop))))

test "after 15 minutes a place that nobody paid for is let go, and not before" :=
  let at := (minutes: Nat) => standings (worked (noon.plus (Duration.ofMinutes minutes)) (saying 2 "open") adaHolds).fst
  at 14 == [(2, Held), (1, Standing.Paid)] ∧ at 15 == [(2, Released), (1, Standing.Paid)]

test "paid after the place was let go: the money goes back" :=
  let let_go := (worked (noon.plus (Duration.ofMinutes 20)) silent adaHolds).fst
  let late := (after let_go (saying 2 "paid") (hook 2)).fst
  let refund: Client.Answers := _ _ =>
    Ok (Http.okText "application/json" "{\"resource\":\"refund\",\"id\":\"re_5B8cwPMGnU\",\"status\":\"queued\"}")
  standings late == [(2, Refunding), (1, Standing.Paid)]
    ∧ standings (worked (noon.plus (Duration.ofMinutes 21)) refund late).fst == [(2, Refunded), (1, Standing.Paid)]

test "the desk against the service's own routes" :=
  let asked := () =>
    Client.answeredBy (request => (after gym (saying 2 "open") request).snd) (() =>
      Client.signedIn (Origin.of "http://gym.internal") (Secret.of "ada-token") (() =>
        Desk.run (Origin.of "http://gym.internal") ["book", "1"]))
  Clock.fixed noon asked == ["booking 2: pay at https://www.mollie.com/checkout/2"]
