namespace Desk.Tests

import Desk.Api (Api, AskView, Clash, NewAsk, RefundView, Report)
import Desk.Cobalt (Account, Refund)
import Desk.Service (respond)
import Desk.Store (Ask, Desk, Row, Standing)
import Std (SafeNat, Clock, Duration, Emit, Http, Instant, Json, List, Nat, Option, Result, Secret, Sql, Text)
import Std.Http (Client, Origin, Problem, Request, Response, Status, Unanswered)
import Std.Sql.Way (Kept, Reversed)

def account: Account := { api = Origin.of "http://cobalt.example", id = "desk", secret = Secret.of "s3cret" }

def noon: Instant := Instant.ofSeconds 1798286400

def okJson (text: Text): Result Response Unanswered := Ok (Http.okText "application/json" text)

--| Pages as company-api.md shows them, not made from our types.
def pageOne: Text :=
  "{\"object\":\"list\",\"data\":[{\"id\":\"rf_1\",\"object\":\"refund\",\"payment\":\"pay_1\",\"amount\":\"24.50\",\"currency\":\"gbp\",\"customer\":\"cus_ada\",\"status\":\"succeeded\",\"reference\":\"desk-1\",\"created\":1798286401},{\"id\":\"rf_2\",\"payment\":\"pay_2\",\"amount\":7.5,\"customer\":{\"id\":\"cus_bob\",\"name\":\"Bob\"},\"status\":\"pending\",\"reference\":null,\"created\":1798286402}],\"next_cursor\":\"c2\"}"

def pageTwo: Text :=
  "{\"object\":\"list\",\"data\":[{\"id\":\"rf_3\",\"payment\":\"pay_3\",\"amount\":\"4111-SECRET\",\"customer\":null,\"status\":\"failed\",\"reference\":null,\"created\":1798286403},{\"id\":\"rf_4\",\"payment\":\"pay_4\",\"amount\":12,\"customer\":null,\"status\":\"under_review\",\"reference\":null,\"created\":1798286404}],\"next_cursor\":null}"

--| The company: a token by a form, one 429, two pages, and a refund for a form with a key.
def cobalt: Client.Answers := count call =>
  let request := call.request
  let bearer := request.bearer.any (.same (Secret.of "t1"))
  if request.path == ["oauth", "token"] then
    if request.body.toText.any (.contains "client_secret=s3cret") then
      okJson "{\"access_token\":\"t1\",\"token_type\":\"bearer\",\"expires_in\":900}"
    else Ok (Response.empty Status.unauthorized)
  else if !bearer then Ok (Response.empty Status.unauthorized)
  else if request.method == Http.Method.Post then
    okJson
      "{\"id\":\"rf_9\",\"payment\":\"pay_9\",\"amount\":\"5.00\",\"customer\":null,\"status\":\"pending\",\"reference\":\"desk-1\",\"created\":1798286409}"
  else if request.query == [] then okJson pageOne
  else if count < 5 then Ok ((Response.empty (Status.of 429)).withHeader "retry-after" "2")
  else okJson pageTwo

def empty: Desk := { asks = [], refunds = [] }

--| What the requests are answered, the lines logged, and the desk afterwards.
def served (company: Client.Answers) (desk: Desk) (requests: List Request): (Desk, List Text, List (Nat, Text)) :=
  Sql.onModel desk Kept (() =>
    Clock.fixed noon (() =>
      Emit.toListIn (() =>
        Client.given company (() =>
          requests.map (request =>
            let response := Http.answer (respond account) request
            (response.status.code, response.body.toText.getOr ""))))))

def sync: Request := Http.Test.postText "/sync" ""

test "a sync keeps the good refunds and logs the bad one without its amount" :=
  let (desk, lines, answers) := served cobalt empty [sync]
  answers == [(200, "{\"sent\":0,\"kept\":3,\"bad\":1,\"whole\":true}")]
    ∧ desk.refunds.map (row => (row.id, row.pence, row.customer, row.status))
      == [
        ("rf_4", 1200, None, "under_review"),
        ("rf_2", 750, Some "cus_bob", "pending"),
        ("rf_1", 2450, Some "cus_ada", "succeeded")
      ]
    ∧ lines
      == ["a refund that doesn't read: [2].amount: expected an amount in pounds such as \"24.50\", found \"***\""]

test "a second sync changes nothing" :=
  (served cobalt empty [sync]).fst == (served cobalt empty [sync, sync]).fst

def asking (request: Text) (pence: Nat): Request :=
  Http.Test.post "/refunds" ({ request, payment = "pay_9", pence = SafeNat.ofNat pence |> .getOr 0 }: NewAsk)

test "asked twice with one number: one request, sent once" :=
  let (desk, _, answers) := served cobalt empty [asking "r1" 500, asking "r1" 500, sync, sync]
  answers.map .fst == [202, 202, 200, 200]
    ∧ desk.asks.map (ask => (ask.request, ask.standing, ask.refund)) == [("r1", Accepted, Some "rf_9")]

test "the company is down: the request waits, and the sync says so" :=
  let down: Client.Answers := _ _ => Err (Unanswered.NotSent "connection refused")
  let (desk, lines, answers) := served down empty [asking "r1" 500, sync]
  answers.map .snd |> .drop 1 == ["{\"sent\":0,\"kept\":0,\"bad\":0,\"whole\":false}"]
    ∧ desk.asks.map .standing == [Waiting]
    ∧ lines.length == 2

test "the client of the desk's own API, against its own routes" :=
  let desk := Origin.of "http://desk.internal"
  let row: Row := {
    id = "rf_1",
    payment = "pay_1",
    pence = 5,
    customer = None,
    status = "pending",
    reference = None,
    created = noon
  }
  let (_, found) := Sql.onModel { empty | refunds = [row] } Kept (() =>
    Clock.fixed noon (() =>
      Emit.toListIn (() =>
        Client.answeredBy (request => Client.given cobalt (() => Http.answer (respond account) request)) (() =>
          (
            (Api.refunds.call desk (Some "pending")).map (.map .id) |> .toOption,
            (Api.refund.call desk "rf_7").mapError (.code) |> .toOption.isSome,
            (Api.ask.call desk { request = "r1", payment = "p", pence = 1 }).map (.isOk) |> .toOption
          )))))
  found == ([], (Some ["rf_1"], False, Some True))

test "keys of the company's that we don't read" :=
  Json.unread (List Refund) "[{\"id\":\"rf_1\",\"payment\":\"pay_1\",\"amount\":\"24.50\",\"currency\":\"gbp\",\"customer\":{\"id\":\"c\"},\"status\":\"failed\",\"created\":1}]"
    == Ok ["[].currency", "[].customer (read by hand)"]

test "one number for two amounts is refused" :=
  (served cobalt empty [asking "r1" 500, asking "r1" 600]).snd.snd.map .fst == [202, 409]

test "a refund that no database can hold is logged, and the others are kept" :=
  let huge := pageTwo.replace "\"amount\":12" "\"amount\":\"99999999999999999999.00\""
  let company: Client.Answers := count call => match cobalt count call with
    | Ok answer if answer.body.toText == Some pageTwo => okJson huge
    | other => other
  let (desk, lines, answers) := served company empty [sync]
  answers.map .fst == [200] ∧ desk.refunds.map .id == ["rf_2", "rf_1"] ∧ lines.length == 2
