-- Chapter 12: a shop's service, which asks the parcel service (quotes.sw) over HTTP what a delivery costs.
import Std (Bool, Clock, Duration, Env, Fail, Http, IO, Json, List, Nat, Net, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Client, Hole, Origin, Path, Problem, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Http.Problem (BadCall, Misread, NoAnswer, NotSent, Refused)
import Std.Net.Step (HangsUp, Says)

-- begin asking
@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

def Parcels.quotes: Path Ask := Path.from "quotes" |> .body Ask

--| What the parcel service at `parcels` asks for a kilogram sent there.
def quoted (parcels: Origin) (postcode: Text): {Client} Result Quote Problem :=
  Client.call Post parcels Parcels.quotes { postcode, grams = 1000 } Quote (within := Duration.ofSeconds 2)
-- end asking

-- begin failed
--| Whether asking the parcel service again later may help: it can't be reached, or says that it is in trouble.
def isOutage (problem: Problem): Bool := match problem with
  | NotSent _ _ => True
  | NoAnswer _ _ => True
  | Refused response _ => 500 ≤ response.status.code ∨ response.status == Status.tooManyRequests
  | Misread misread => misread.status.any (status => 500 ≤ status.code)
  | BadCall _ _ => False

--| The shop's answer to a problem that it has no better answer for. An outage is a 503. The rest is a mistake, ours or
--| theirs, that asking again won't mend: a 500. The caller is told neither reason, and the log is told both.
def failed (problem: Problem): {Throw ApiError, Fail} a :=
  if isOutage problem then
    let error: ApiError := {
      status = Status.serviceUnavailable,
      code = "no_price",
      message = "we can't say what delivery costs just now",
      details = Json.JNull,
      reason = Some problem.describe
    }
    Throw.throw (error.withHeaders [("retry-after", "5")])
  problem.fail
-- end failed

-- begin respond
@[json]
type Delivery = { postcode: Text, @[json.digits] pence: Nat }

def Paths.delivery: Path Text := Path.from "delivery" |> .hole (Hole.text "postcode")

def delivery (parcels: Origin) (postcode: Text): {Client, Throw ApiError, Fail} Delivery :=
  match quoted parcels postcode with
    | Ok quote => { postcode, pence = quote.pence }
    | Err problem =>
      if problem.code == Some "no_delivery" then
        Http.refuse Status.unprocessable "no_delivery" "we don't deliver to ${postcode}"
      failed problem

def respond (parcels: Origin) (request: Request): {Client, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Get Paths.delivery (postcode => Http.ok (delivery parcels postcode))] request
-- end respond

-- begin main
def main(): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let parcels := Origin.fromEnv "PARCELS_URL"
      let port := ((Env.getOr "PORT" "8081").toNat).orFail "PORT: expected a number"
      Client.overNet (() => Http.serveWith (port := port) (respond parcels)))))
-- end main

-- begin tests
def parcels: Origin := Origin.of "http://parcels.internal:8080"

--| The parcel service as the tests have it, on the path the shop uses.
def Parcels.fake: Http.Routes e := [
  Route.on Post Parcels.quotes (ask =>
    if ask.postcode == "EH1" then Http.ok ({ pence = 290 }: Quote)
    else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there")
]

test "a price, and a place nobody delivers to" :=
  let asked := (postcode: Text) =>
    let request := { Http.Test.get "/" | path = ["delivery", postcode] }
    (Client.answeredBy Parcels.fake.answer (() => Http.answer (respond parcels) request)).body.toTextLossy
  asked "EH1" == "{\"postcode\":\"EH1\",\"pence\":290}" ∧ (asked "ROCKALL").contains "no_delivery"

--| The whole shop on a scripted network, asked once: `parcel` is what the
--| parcel service does when it is connected to.
def served (parcel: List Net.Step) (faults: Net.Faults := Net.Faults.none): {Partial} Http.Test.Served :=
  let caller := [Says (Http.Test.get "/delivery/EH1").toBytes, HangsUp]
  Http.Test.scripted (if faults.connect.isEmpty then [caller, parcel] else [caller]) (faults := faults) (() =>
    Client.overNet (() => Http.Test.serve (respond parcels)))

test "over the network: what each side is sent" :=
  let ran := served [Says ((Http.ok ({ pence = 290 }: Quote)).toBytes (method := Post) (close := True))]
  ran.statuses == ["HTTP/1.1 200 OK"]
    ∧ ran.called.map .heard
      == ["POST /quotes HTTP/1.1\r\nhost: parcels.internal:8080\r\nuser-agent: stitchwort\r\ncontent-type: application/json\r\naccept-encoding: identity\r\ncontent-length: 31\r\nconnection: close\r\n\r\n{\"postcode\":\"EH1\",\"grams\":1000}"]

test "a parcel service that is down, or silent, is a 503, and the log says why" :=
  let down := served [] (faults := { Net.Faults.none | connect = [Net.Error.Refused] })
  let silent := served []
  [down, silent].map .statuses == [["HTTP/1.1 503 Service Unavailable"], ["HTTP/1.1 503 Service Unavailable"]]
    ∧ down.lines.contains
        "503 GET /delivery/EH1: no_price: POST http://parcels.internal:8080/quotes: not sent: connection refused"
    ∧ silent.elapsed == Duration.ofSeconds 2

test "a 503 is for an outage: an answer that is no price is a 500" :=
  let status := (answer: Response) =>
    (Client.answeredBy (_ => answer) (() => Http.answer (respond parcels) (Http.Test.get "/delivery/EH1"))).status.code
  [
    status (Response.empty Status.serviceUnavailable),
    status (Response.empty Status.tooManyRequests),
    status (Response.empty Status.notFound),
    status (Http.okText "application/json" "{\"price\":290}")
  ]
    == [503, 503, 500, 500]
-- end tests
