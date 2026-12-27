namespace Workshop.Tests.Service

--| The service and the worker, with no network and no database.
import Std (Bool, Clock, Crypto, Date, Fail, Http, IO, Instant, Json, List, Map, Nat, Option, Result, Secret, Sql, Text)
import Std.Http (Client, Origin, Request, Response, Route, Status, Unanswered)
import Std.Http.Method (Get, Post)
import Std.Sql.Way (Kept, Reversed)
import Workshop (Payments, Service, Work)
import Workshop.Service (NewBooking, Settings)
import Workshop.Tables (Asked, Desk, Paid, Role, Shop, Taking)

def settings: Settings := {
  apis = { payments = Origin.of "http://pay.test", messages = Origin.of "http://messages.test" },
  hookKey = Secret.of "whsec"
}

def noon: Instant := Instant.at (Date.of 2026 12 26) 12 0 0

def start: Shop := { Shop.empty |
  staff = [
    { id = 1, name = "ada", token_hash = Crypto.sha256Hex "desk", role = Desk },
    { id = 2, name = "rae", token_hash = Crypto.sha256Hex "look", role = Role.Reader }
  ]
}

--| A payment as the API's manual shows it, copied and not made from our types.
def manual (status: Text): Text :=
  "{\"id\":\"pay_1\",\"object\":\"payment\",\"amount\":1500,\"currency\":\"gbp\",\"status\":\"${status}\",\"created\":1798308207,\"metadata\":{\"booking\":\"1\"},\"failure_code\":null}"

def json (status: Status) (body: Text): Response := Response.ofText status "application/json" body

def book: Request :=
  Http.Test.post "/bookings"
    ({
      reference = "r1",
      customer = "Ada",
      bike = "tandem",
      day = Date.of 2026 12 30,
      pence = 1500,
      card = "card_visa"
    }: NewBooking)

def by (token: Text) (request: Request): {Fail} Request :=
  Http.Test.withHeader request "authorization" "Bearer ${token}"

--| The answers to `requests`, with the APIs played by `api`; then the shop, and what was logged.
def served (api: Request → Response) (shop: Shop) (requests: List Request): (Shop, List (Nat, Text)) :=
  Sql.onModel shop { reversed = False, numbers = [1, 2, 3] } (() =>
    Clock.fixed noon (() =>
      Client.answeredBy api (() =>
        (IO.simulate [] (() =>
          requests.map (request =>
            let answer := Http.answer (Service.respond settings) request
            (answer.status.code, answer.body.toText.getOr "")))).snd)))

def states (shop: Shop): List Taking := shop.deposits.map .state

test "what we read of the manual's payment, and the keys we leave" :=
  Json.unread Payments.Payment (manual "succeeded") == Ok ["object", "failure_code"]

test "a booking is saved, and its deposit taken" :=
  let (shop, answers) := served (_ => json Status.ok (manual "succeeded")) start [by "desk" book]
  answers.map .fst == [201] ∧ states shop == [Paid] ∧ shop.notices.length == 1

test "whatever the payment API says, the booking is saved and the deposit still to be settled" :=
  [
    json Status.ok "<html>Bad gateway</html>",
    json Status.internalError "{\"error\":{\"type\":\"api_error\",\"code\":null,\"message\":\"oops\"}}",
    json Status.tooManyRequests "",
    json Status.ok (manual "in_review")
  ].all
    (answer =>
      let (shop, answers) := served (_ => answer) start [by "desk" book]
      answers.map .fst == [201] ∧ states shop == [Asked] ∧ shop.notices == [])

test "a declined card" :=
  let declined :=
    json
      (Status.of 402)
      "{\"error\":{\"type\":\"card_error\",\"code\":\"card_declined\",\"message\":\"no\",\"param\":\"source\"}}"
  states (served (_ => declined) start [by "desk" book]).fst == [Taking.Failed]

test "a reader may look and not book; a stranger neither" :=
  let asks := [by "look" book, by "look" (Http.Test.get "/bookings"), book, Http.Test.get "/bookings"]
  (served (_ => json Status.ok (manual "succeeded")) start asks).snd.map .fst == [403, 200, 401, 401]

test "a deposit that is paid is given back when the booking is cancelled, and one being taken stops the cancelling" :=
  let cancel := by "desk" (Http.Test.postText "/bookings/1/cancel" "")
  let paid := served (_ => json Status.ok (manual "succeeded")) start [by "desk" book, cancel, cancel]
  let asked := served (_ => json Status.serviceUnavailable "") start [by "desk" book, cancel]
  paid.snd.map .fst == [201, 200, 200] ∧ states paid.fst == [Taking.RefundOwed] ∧ asked.snd.map .fst == [201, 409]

--| The API's event about the manual's payment, signed at noon.
def event (id status: Text): {Fail} Request :=
  let body :=
    "{\"id\":\"${id}\",\"object\":\"event\",\"type\":\"payment.${status}\",\"created\":1798308207,\"data\":{\"object\":${manual status}}}"
  let time := "${noon.toSeconds}"
  let hash := Crypto.hex (Crypto.hmacSha256 "whsec".utf8 "${time}.${body}".utf8)
  Http.Test.withHeader (Http.Test.postText "/webhooks/payments" body) "pay-signature" "t=${time},v1=${hash}"

test "an event settles the deposit once, however often it comes" :=
  let (shop, answers) := served (_ => json Status.serviceUnavailable "") start [
    by "desk" book,
    event "e1" "succeeded",
    event "e1" "succeeded"
  ]
  answers.map .fst == [201, 200, 200] ∧ states shop == [Paid] ∧ shop.notices.length == 1 ∧ shop.events.length == 1

test "an event with a wrong signature changes nothing" :=
  let forged := { event "e1" "succeeded" | body = "{}".utf8 }
  let (shop, answers) := served (_ => json Status.serviceUnavailable "") start [by "desk" book, forged]
  answers.map .fst == [201, 401] ∧ states shop == [Asked]

test "a caller who asks twice books once" :=
  let (shop, answers) := served (_ => json Status.ok (manual "succeeded")) start [by "desk" book, by "desk" book]
  answers.map .fst == [201, 201] ∧ answers.head == answers.last ∧ shop.bookings.length == 1

--| One request, answered as the service would at noon, with the payment API saying `answer`.
def alone (answer: Response) (request: Request): () → {Sql Shop} Nat := () =>
  Clock.fixed noon (() =>
    Client.answeredBy (_ => answer) (() =>
      (IO.simulate [] (() => (Http.answer (Service.respond settings) request).status.code)).snd))

test "the event and our own call, in every order they can fall in: paid once, told once" :=
  let (waiting, _) := served (_ => json Status.serviceUnavailable "") start [by "desk" book]
  let again := by "desk" book
  (Sql.everyOrder
    (alone (json Status.ok (manual "succeeded")))
    waiting
    [again, event "e1" "succeeded"]
    (pieces := 16)).all
    (after => states after.now == [Paid] ∧ after.now.notices.length == 1 ∧ after.now.bookings.length == 1)
