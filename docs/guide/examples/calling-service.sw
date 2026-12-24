-- Chapter 12: a service whose handlers ask another service, over a connection it makes itself.
import Std (Bytes, Duration, Fail, Http, IO, List, Nat, Net, Option, Result, Socket, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Route, Status)
import Std.Http.Method (Get)
import Std.Net.Received (Arrived)
import Std.Net.Step (Says)

-- begin stock
ability Stock where
  count: Text → {Stock} Result Nat Net.Error

def warehouse: Net.Address := { host = "warehouse.internal", port = 4000 }

--| How long the warehouse has to take the connection, and then to answer.
def limit: Duration := Duration.ofSeconds 2

-- Receives until a whole line has come, for at most `turns` pieces.
def line (socket: Socket) (sofar: Bytes): (turns: Nat) → {Net} Option Text
  | 0 => None
  | Succ turns =>
    match Net.receive (socket, limit) with
      | Ok (Arrived bytes) =>
        let all := sofar.append bytes
        match all.toTextLossy.stripSuffix "\n" with
          | Some whole => Some whole
          | None => line socket all turns
      | _ => None

--| Asks the warehouse how many of `item` it has: one line there, one back.
def counted (item: Text): {Net} Result Nat Net.Error := match Net.connect (warehouse, limit) with
  | Err error => Err error
  | Ok socket =>
    let _ := Net.send (socket, ["COUNT ${item}\n".utf8], limit)
    let answer := line socket Bytes.empty 10
    Net.close socket
    match answer.flatMap (.toNat) with
      | Some count => Ok count
      | None => Err (Net.Error.Other "the warehouse didn't answer with a number")

--| Runs a computation, asking the warehouse over the network for each count.
def Stock.overNet (prog: () → {Stock, Net | e} r): {Net | e} r :=
  handle prog() with
    | return x => x
    | Stock.count item, k => k (counted item)
-- end stock

-- begin respond
def Paths.item: Path Text := Path.from "stock" |> .hole (Hole.text "item")

def respond (request: Http.Request): {Throw ApiError, Fail, Stock} Response :=
  Http.Routes.respond
    [
      Route.on Get Paths.item (item =>
        match Stock.count item with
          | Ok count => Http.ok "${count} in stock"
          | Err _ => Http.refuse Status.serviceUnavailable "warehouse_down" "the warehouse isn't answering")
    ]
    request
-- end respond

-- begin tests
--| What a run of the service left behind: the first line of what each
--| caller was sent, what the warehouse was sent, the machine it was
--| connected to, and the seconds the run took on the test's clock. The
--| server gives each caller a second after its answer to hang up, so a
--| run takes a second for each caller besides what the warehouse costs.
type Ran = {
  answered: List Text,
  asked: List Text,
  called: List Text,
  seconds: Nat
}

--| The whole service on a scripted network: the server's loop, with the
--| warehouse asked over the same network. `peers` are met in order, one at
--| each `accept` and each `connect`: a caller of the service, then the
--| warehouse it calls for that caller's request.
def served (faults: Net.Faults) (peers: List (List Net.Step)): {Partial} Ran :=
  let ran := Http.Test.scripted peers (faults := faults) (() => Stock.overNet (() => Http.Test.serve respond))
  {
    answered = ran.statuses,
    asked = ran.called.map .heard,
    called = ran.called.filterMap (.connectedTo.map (.host)),
    seconds = ran.elapsed.toMillis / 1000
  }

def caller: List Net.Step := [Says "GET /stock/nails HTTP/1.1\r\nHost: shop\r\n\r\n".utf8]

test "a caller is answered from what the warehouse said" :=
  served Net.Faults.none [caller, [Says "12\n".utf8]]
    == { answered = ["HTTP/1.1 200 OK"], asked = ["COUNT nails\n"], called = ["warehouse.internal"], seconds = 1 }

test "a warehouse that is down is a 503, and the next caller is still served" :=
  served { Net.Faults.none | connect = [Net.Error.Refused] } [caller, caller, [Says "7\n".utf8]]
    == {
      answered = ["HTTP/1.1 503 Service Unavailable", "HTTP/1.1 200 OK"],
      asked = ["COUNT nails\n"],
      called = ["warehouse.internal"],
      seconds = 2
    }

test "a warehouse that never takes the connection costs the caller the connect's two seconds, and no more" :=
  served { Net.Faults.none | connect = [Net.Error.TimedOut] } [caller]
    == { answered = ["HTTP/1.1 503 Service Unavailable"], asked = [], called = [], seconds = 2 + 1 }

test "the routes alone, with the warehouse played by a handler" :=
  let stocked := (prog: () → {Stock} Response) =>
    handle prog() with
      | return x => x
      | Stock.count _, k => k (Ok 3)
  stocked (() => Http.answer respond (Http.Test.get "/stock/nails")) == Http.ok "3 in stock"
-- end tests

-- begin main
def main(): {IO, Fail, Partial} () := Net.real (() => Stock.overNet (() => Http.serveWith respond))
-- end main
