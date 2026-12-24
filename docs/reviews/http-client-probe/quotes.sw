-- A probe of docs/proposals/http-client.md (SW-7855): the paper's client,
-- written as an ordinary program with today's compiler, and the guide's quote
-- service asking a second service for its rates.
--
--   $ stitchwort test quotes.sw
--   $ stitchwort run quotes.sw      (what the quote's caller sees, failure by failure)
--
-- Part 1 is what would be std; part 2 the service that is called; part 3 the
-- service that calls it; part 4 the tests. mistakes.sw.txt has the programs
-- that are refused, and their messages. There is no socket in it: `Net` can't
-- open a connection, so `Dial` stands in for the operation it would need.
import Std (
  Bytes,
  Clock,
  Duration,
  Fail,
  Http,
  IO,
  Instant,
  Json,
  List,
  Listener,
  Nat,
  Net,
  Option,
  Result,
  SafeNat,
  Socket,
  Text,
  Throw
)
import Std.Http (ApiError, Hole, Method, Path, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Http.Wire.Chunks (Bad, Wait, Whole)
import Std.Http.Wire.Framing (Chunked, Length)

-- Part 1: the client

--| Where a service is. `http` only, as the paper's stages 1 to 6.
type Origin = { host: Text, port: Nat }

--| `Net`'s missing operation, as an ability of its own.
ability Dial where
  connect: (Origin, Duration) → {Dial} Result Socket Net.Error

--| Why a call got no response, by what the other side may have done.
type ClientError =
  | NotSent (why: Text)
  | NoAnswer (why: Text)
  | BadAnswer (why: Text)

--| One call. `within` is for the whole of it.
type Call = {
  to: Origin,
  request: Http.Request,
  within: Duration := Duration.ofSeconds 5,
  limits: Http.Limits := Http.Limits.default
}

ability Client where
  send: Call → {Client} Result Response ClientError

-- Reading a response (§7.3)

--| What the bytes so far hold.
type Answer =
  | Unfinished
  | Answered (response: Response)
  | Unreadable (why: Text)

--| The status line's code, 100 to 599.
def statusLine (line: Bytes): {Throw Text} Nat :=
  let rest :=
    if line.startsWith "HTTP/1.1 ".utf8 ∨ line.startsWith "HTTP/1.0 ".utf8 then line.drop 9
    else Throw.throw "the answer doesn't start with HTTP/1.1 and a status"
  Throw.ensure (rest.toList.all (byte => 32 ≤ byte.value ∧ byte.value ≠ 127)) "the status line has a control byte"
  let code := ((rest.take 3).toNatDecimal (maxDigits := 3)).orThrow "the status isn't three digits"
  Throw.ensure (100 ≤ code ∧ code ≤ 599 ∧ (rest.drop 3).startsWith " ".utf8) "the status isn't three digits and a space"
  code

--| Where the body ends. A length and an encoding are read by the server's own
--| rules; neither is refused, since a connection cut short would look the same.
def bodyEnd (limits: Http.Limits) (headers: Http.Headers): {Throw Text} Http.Wire.Framing :=
  Throw.ensure
    ((headers.get "content-length").isSome ∨ (headers.get "transfer-encoding").isSome)
    "the answer doesn't say where it ends"
  Throw.ensure
    ((headers.getAll "content-encoding").all (.toAsciiLower == "identity"))
    "the answer is compressed, which wasn't asked for"
  Throw.mapError (.reason) (() => Http.Wire.framing limits False headers)

--| The answer in `bytes` to a request made with `method`. At most `interim`
--| 1xx answers before it are dropped.
def Answer.read (limits: Http.Limits) (method: Method) (bytes: Bytes): (interim: Nat) → {Throw Text} Answer
  | 0 => Unreadable "too many 1xx answers"
  | Succ interim =>
    match (bytes.take limits.headers).find 0 "\r\n\r\n".utf8 with
      | None =>
        Throw.ensure (bytes.length < limits.headers) "the answer's headers are over ${limits.headers} bytes"
        Unfinished
      | Some blank =>
        let after := bytes.drop (blank + 4)
        let lines := (bytes.take blank).split "\r\n".utf8
        let code := statusLine (lines.head.getOr Bytes.empty)
        Throw.ensure (lines.length ≤ limits.headerLines + 1) "the answer has over ${limits.headerLines} header lines"
        let headers: Http.Headers := { entries = Throw.mapError (.reason) (() => (lines.drop 1).map Http.Wire.header) }
        match Status.parse code with
          | None => Answer.read limits method after interim
          | Some status =>
            let whole := (body: Bytes) => Answered { status, headers, body }
            if method == Method.Head ∨ status.bodiless then whole Bytes.empty
            else
              match bodyEnd limits headers with
                | Length count => if after.length < count then Unfinished else whole (after.take count)
                | Chunked =>
                  match Http.Wire.chunks limits.body [] after with
                    | Wait _ _ _ _ => Unfinished
                    | Whole body _ => whole body
                    | Bad refusal => Unreadable refusal.reason

def Answer.of (call: Call) (bytes: Bytes): Answer :=
  match Throw.toResult (() => Answer.read call.limits call.request.method bytes (interim := 5)) with
    | Ok answer => answer
    | Err why => Unreadable why

-- The client over a network (§6)

--| Receives until the answer is whole or `deadline` (by `Clock.elapsed`, in
--| microseconds). `turns` bounds the receives: each that goes on brings a byte,
--| and the limits allow only so many.
def hear (call: Call) (socket: Socket) (deadline: Nat) (heard: Bytes):
    (turns: Nat) → {Net, Clock} Result Response ClientError
  | 0 => Err (BadAnswer "the answer is over the limits")
  | Succ turns =>
    match Answer.of call heard with
      | Answered response => Ok response
      | Unreadable why => Err (BadAnswer why)
      | Unfinished =>
        match Net.receive (socket, Duration.ofMicros (deadline - (Clock.elapsed ()).toMicros)) with
          | Ok (Net.Received.Arrived bytes) => hear call socket deadline (heard.append bytes) turns
          | Ok Net.Received.TimedOut => Err (NoAnswer "no whole answer in ${call.within.toMillis} ms")
          | Ok Net.Received.Closed => Err (NoAnswer "hung up after ${heard.length} bytes of an answer")
          | Err error => Err (NoAnswer (Http.Serve.why error))

--| One call, on a connection of its own.
def exchange (call: Call): {Dial, Net, Clock} Result Response ClientError :=
  let deadline := (Clock.elapsed ()).toMicros + call.within.toMicros
  let left := () => Duration.ofMicros (deadline - (Clock.elapsed ()).toMicros)
  match Dial.connect (call.to, Duration.ofMicros (Nat.min call.within.toMicros 2000000)) with
    | Err error => Err (NotSent (Http.Serve.why error))
    | Ok socket =>
      let host := (Http.Header.parse "host" "${call.to.host}:${call.to.port}").toList
      let others := call.request.headers.entries.filter (.name != "host")
      let request := { call.request | headers = { entries = host ++ others } }
      let answer := match Net.send (socket, [request.toBytes], left ()) with
        | Ok _ => hear call socket deadline Bytes.empty (call.limits.headers * 5 + call.limits.body * 13 + 100)
        | Err error => Err (NoAnswer (Http.Serve.why error))
      Net.close socket
      answer

--| The client over the network its program may use too: the program is typed
--| with `Dial`, `Net` and `Clock`, so a server can run inside it (§2).
def Client.overNet (prog: () → {Client, Dial, Net, Clock | e} a): {Dial, Net, Clock | e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume => resume (exchange call)

--| Connections to scripted peers: each `connect` to an origin that is `up`
--| takes the script's next caller as its peer, and any other is refused. So
--| a script lists callers and peers together, in the order they connect.
def Dial.scripted (up: List Origin) (prog: () → {Dial, Net | e} a): {Net | e} a :=
  handle prog() with
    | return result => result
    | Dial.connect ask, resume =>
      if ask.fst ∈ up then resume (Net.accept (Listener.fromNumber 0))
      else resume (Err (Net.Error.Other "connection refused"))

--| The other service's own routes, in memory (§8.2).
def Client.answeredBy (respond: Http.Request → {e} Response) (prog: () → {Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Client.send call, resume => resume (Ok (respond call.request))

-- One definition for both sides (§4)

--| A method, a path and what a success answers with.
type Endpoint (a b: Type) = {
  method: Method,
  path: Path a,
  success: Status,
  codec: Json.Codec b
}

def Endpoint.of (method: Method) (path: Path a) (b: Type) [auto codec: Json.Codec b]: Endpoint a b :=
  { method, path, success = Status.ok, codec }

--| The server's side: the handler gives a `b`, not a response.
def Endpoint.serve (endpoint: Endpoint a b) (handler: a → {Throw ApiError, Fail | e} b): Route e :=
  Route.on endpoint.method endpoint.path (holes =>
    Http.respond [codec := endpoint.codec] endpoint.success (handler holes))

--| What went wrong with a typed call.
type Problem =
  | Unaddressed -- not in the paper: what a hole holds can't be written in an address
  | Failed (error: ClientError)
  | Refused (status: Status) (code: Option Text)
  | Misread (why: Text)

--| The client's side.
def Endpoint.call (endpoint: Endpoint a b) (to: Origin) (holes: a): {Client} Result b Problem :=
  match Http.Request.to endpoint.method endpoint.path holes with
    | None => Err Unaddressed
    | Some request =>
      match Client.send { to, request } with
        | Err error => Err (Failed error)
        | Ok response =>
          if 200 ≤ response.status.code ∧ response.status.code ≤ 299 then
            (response.json [codec := endpoint.codec] b).mapError Misread
          else
            let code := match (response.json Json).toOption.flatMap (.field "code") with
              | Some (Json.JText code) => Some code
              | _ => None
            Err (Refused response.status code)

--| For a log, never for a caller.
def Problem.describe: Problem → Text
  | Unaddressed => "what was asked for can't be written in an address"
  | Failed (NotSent why) => "not sent: ${why}"
  | Failed (NoAnswer why) => "no answer: ${why}"
  | Failed (BadAnswer why) => "bad answer: ${why}"
  | Refused status code => "refused: ${status.code} ${code.getOr "with no code"}"
  | Misread why => "misread: ${why}"

-- Part 2: the rates service, and the module it shares

--| What a zone costs. The rule travels with the type: a rate that breaks it
--| isn't read.
@[json]
type Rate = {
  zone: Text,
  @[json.digits] pencePer100g: Nat,
  ok: pencePer100g ≤ 15
}

--| `GET /rates/{postcode}`: all there is to share.
def Rates.rate: Endpoint Text Rate := Endpoint.of Get (Path.from "rates" |> .hole (Hole.text "postcode")) Rate

def rateOf (postcode: Text): {Throw ApiError} Rate := match postcode with
  | "EH" ++ _ => { zone = "Mainland", pencePer100g = 4 }
  | "IV" ++ _ => { zone = "Highlands", pencePer100g = 7 }
  | _ => Http.refuse Status.notFound "no_such_postcode" "no rate for that postcode"

def Rates.routes: Http.Routes e := [Endpoint.serve Rates.rate rateOf]

-- Part 3: the quote service

@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

--| What pricing needs, in its own words.
ability Rates where
  find: Text → {Rates} Option Rate

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): Option Weight := if h: 0 < grams ∧ grams ≤ 30000 then Some { grams, ok = h } else None

def Tariff.pence (rate: Rate) (weight: Weight): Nat := 250 + rate.pencePer100g * (weight.grams / 100)

def quote (ask: Ask): {Rates, Throw ApiError} Quote :=
  let Some weight := Weight.parse ask.grams.toNat
    else Http.refuse Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"
  let Some rate := Rates.find ask.postcode else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  { pence = Tariff.pence rate weight }

def respond (request: Http.Request): {Rates, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask))] request

def ratesAt: Origin := { host = "rates", port = 8080 }

--| How rates are got: every failure of the call, given its meaning here.
def Rates.overHttp (prog: () → {Rates, Throw ApiError | e} a): {Client, Throw ApiError | e} a :=
  handle prog() with
    | return result => result
    | Rates.find postcode, resume =>
      match Rates.rate.call ratesAt postcode with
        | Ok rate => resume (Some rate)
        | Err Unaddressed => resume None
        | Err (Refused status code) =>
          if status == Status.notFound ∧ code == Some "no_such_postcode" then resume None
          else Http.refuse (Status.of 502) "rates_refused" "the rates service refused"
        | Err (Misread _) | Err (Failed (BadAnswer _)) =>
          Http.refuse (Status.of 502) "rates_misread" "the rates service answered oddly"
        | Err (Failed _) => Http.refuse (Status.of 503) "rates_unavailable" "try again shortly"

--| The service with its rates got by HTTP, as `main` would serve it.
def overHttp (request: Http.Request): {Client, Throw ApiError, Fail} Response := Rates.overHttp (() => respond request)

--| The domain's fake (§8.1): no HTTP at all.
def Rates.fixed (table: List (Text, Rate)) (prog: () → {Rates | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Rates.find postcode, resume => resume (table.lookup postcode)

--| No quote is over £47.50. It holds of a rate from outside because `Rate`'s
--| rule was checked as it was read.
theorem Tariff.neverOver ∀ (rate: Rate) (weight: Weight): Tariff.pence rate weight ≤ 4750 :=
  let cheap := rate.ok
  let light := weight.ok
  let hundreds: weight.grams / 100 ≤ 300 := arithmetic
  let most := Nat.leMulLeft (weight.grams / 100) 300 rate.pencePer100g hundreds
  arithmetic

-- The same service, refusing in a type of its own. `Rates.overHttp` can't go
-- round it: a row holds one `Throw` (mistakes.sw.txt). These two can.

type Refusal = | WeightRefused | NoDelivery | RatesDown (why: Text)

def priced (ask: Ask): {Rates, Throw Refusal} Quote :=
  let Some weight := Weight.parse ask.grams.toNat else Throw.throw WeightRefused
  let Some rate := Rates.find ask.postcode else Throw.throw NoDelivery
  { pence = Tariff.pence rate weight }

--| Rates by HTTP, for a program that refuses with any type `err`: `down` says
--| what a failed call is among its refusals.
def Rates.overHttpOr (down: Problem → err) (prog: () → {Rates, Throw err | e} a): {Client, Throw err | e} a :=
  handle prog() with
    | return result => result
    | Rates.find postcode, resume =>
      match Rates.rate.call ratesAt postcode with
        | Ok rate => resume (Some rate)
        | Err Unaddressed => resume None
        | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => Throw.throw (down problem)

--| Rates by HTTP, a failed call being a `Fail`: a 500, its reason printed by
--| the server, and nothing for the author to decide.
def Rates.overHttpOrFail (prog: () → {Rates, Fail | e} a): {Client, Fail | e} a :=
  handle prog() with
    | return result => result
    | Rates.find postcode, resume =>
      match Rates.rate.call ratesAt postcode with
        | Ok rate => resume (Some rate)
        | Err Unaddressed => resume None
        | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => Fail.fail "rates: ${problem.describe}"

--| The client on the machine's own network, as far as it goes today: `Net`
--| can't connect, so every call is `NotSent`.
def Client.real (prog: () → {Client, Dial, Net, Clock, IO | e} a): {IO | e} a :=
  Net.real (() => Clock.real (() => Dial.none (() => Client.overNet prog)))

def Dial.none (prog: () → {Dial | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Dial.connect _, resume => resume (Err (Net.Error.Other "`Net` can't open a connection yet"))

--| The whole program (§0): it checks, and answers 503 for want of a `connect`.
def serve(): {IO, Fail, Partial} () := Client.real (() => Http.serveWith (port := 8099) overHttp)

-- Part 4: tests, and the failures as the quote's caller meets them

def ask (postcode: Text): Http.Request := Http.Test.post "/quotes" ({ postcode, grams = 1000 }: Ask)

def shown (response: Response): Text := "${response.status.code} ${response.body.toText.getOrElse "?"}"

test "the domain's fake: no HTTP at all" :=
  shown
    (Rates.fixed [("IV27 4AA", { zone = "Highlands", pencePer100g = 7 })] (() => Http.answer respond (ask "IV27 4AA")))
    == "200 {\"pence\":320}"

--| A quote with the rates service's own routes answering in memory.
def inMemory (postcode: Text): Text :=
  shown (Client.answeredBy Rates.routes.answer (() => Http.answer overHttp (ask postcode)))

test "the other service's own routes are the fake" := inMemory "IV27 4AA" == "200 {\"pence\":320}"

test "no such postcode there, and one that has no address, are both our 422" :=
  [inMemory "ZZ1", inMemory "", inMemory ".."].all (.startsWith "422 {\"code\":\"no_delivery\"")

--| One rates service, as the network sees it: whether it takes connections,
--| and what it does once one is made.
type Peer = { name: Text, up: Bool, steps: List Net.Step }

--| What the quote's caller is answered when the rates service is `peer`, and
--| how long it took in milliseconds, over a scripted network.
def Peer.quoted (peer: Peer): (Text, Nat) :=
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    let answer :=
      (Net.scriptedTimed Net.Faults.none [peer.steps] (() =>
        Dial.scripted (if peer.up then [ratesAt] else []) (() =>
          Client.overNet (() => Http.answer overHttp (ask "IV27 4AA"))))).fst
    (shown answer, (Clock.elapsed ()).toMillis)))

def says (text: Text): Net.Step := Net.Step.Says text.utf8

--| An answer with this first line and body, and its length.
def answer (status body: Text): Text := "HTTP/1.1 ${status}\r\ncontent-length: ${body.utf8.length}\r\n\r\n${body}"

def good: Text := answer "200 OK" "{\"zone\":\"Highlands\",\"pencePer100g\":7}"

def wait (seconds: Nat): Net.Step := Net.Step.Waits (Duration.ofSeconds seconds)

--| One byte a second.
def dripping (text: Text): List Net.Step := (Net.Step.inPieces 1 text.utf8).flatMap (step => [wait 1, step])

def peers: List Peer := [
  { name = "a good answer", up = True, steps = [says good] },
  { name = "the same, a byte at a time", up = True, steps = Net.Step.inPieces 1 good.utf8 },
  { name = "refused connection", up = False, steps = [] },
  { name = "silence", up = True, steps = [] },
  { name = "a byte a second", up = True, steps = dripping good },
  { name = "half an answer", up = True, steps = [says (good.take 60), Net.Step.HangsUp] },
  { name = "reset", up = True, steps = [Net.Step.Resets] },
  { name = "status 500", up = True, steps = [says (answer "500 Internal Server Error" "{}")] },
  { name = "somebody else's 404", up = True, steps = [says (answer "404 Not Found" "no such page")] },
  { name = "a body of the wrong shape", up = True, steps = [says (answer "200 OK" "{\"zone\":\"Highlands\"}")] },
  {
    name = "a rate that breaks its rule",
    up = True,
    steps = [says (answer "200 OK" "{\"zone\":\"H\",\"pencePer100g\":700}")]
  },
  { name = "an answer with no end", up = True, steps = [says "HTTP/1.1 200 OK\r\n\r\n{}"] },
  { name = "not HTTP", up = True, steps = [says "SSH-2.0-OpenSSH_9.6\r\n\r\n"] }
]

test "each failure, as a status and a time" :=
  peers.map (peer => ((peer.quoted).fst.take 3, (peer.quoted).snd))
    == [
      ("200", 0),
      ("200", 0),
      ("503", 0),
      ("503", 5000),
      ("503", 5000),
      ("503", 0),
      ("503", 0),
      ("502", 0),
      ("502", 0),
      ("502", 0),
      ("502", 0),
      ("502", 0),
      ("502", 0)
    ]

--| The quote server and its client on one scripted network: `script` is the
--| server's callers and the peers they lead to, in the order they connect.
--| What each heard, and the lines the server printed.
def together (script: List (List Net.Step)) (up: List Origin): {Partial} (List Text, List Text) :=
  let ((lines, _), callers) := Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed Net.Faults.none script (() =>
      Std.Emit.toListIn (() =>
        Fail.toResult (() =>
          Dial.scripted up (() =>
            Client.overNet (() =>
              Http.serveOver
                {
                  now = () => Clock.now (),
                  elapsed = () => Clock.elapsed (),
                  pause = duration => Clock.pause duration,
                  say = line => Std.Emit.emit line
                }
                Net.Interface.Loopback
                8099
                {}
                (request => Http.outcome overHttp request)))))))
  (callers.map (.heard), lines)

def firstLine (text: Text): Text := ((text.splitOnce "\r\n").map (.fst)).getOr text

test "server and client on one network: the caller, then the peer the client dialled" :=
  let (heard, _) := together [[Net.Step.Says (ask "IV27 4AA").toBytes], [says good]] [ratesAt]
  heard.map firstLine == ["HTTP/1.1 200 OK", "GET /rates/IV27%204AA HTTP/1.1"]

test "a rates service that is down leaves nothing in the server's log" :=
  let (heard, lines) := together [[Net.Step.Says (ask "IV27 4AA").toBytes]] []
  (heard.map firstLine, lines) == (["HTTP/1.1 503 Service Unavailable"], ["listening on 127.0.0.1:8099", "stopped"])

--| `priced` under a client that answers with `status` and `body`, both ways.
def pricedWith (status: Status) (body: Text): (Result Quote Refusal, Result (Result Quote Refusal) Text) :=
  let asked: Ask := { postcode = "IV27 4AA", grams = 1000 }
  let there := (_: Http.Request) => { Response.empty status | body = body.utf8 }
  (
    Client.answeredBy there (() =>
      Throw.toResult (() => Rates.overHttpOr (problem => RatesDown problem.describe) (() => priced asked))),
    Client.answeredBy there (() =>
      Fail.toResult (() => Throw.toResult (() => Rates.overHttpOrFail (() => priced asked))))
  )

test "a service with refusals of its own: the call's failure as one of them, or as a Fail" :=
  pricedWith (Status.of 500) "{}"
    == (Err (RatesDown "refused: 500 with no code"), Err "rates: refused: 500 with no code")
    ∧ pricedWith Status.notFound "{\"code\":\"no_such_postcode\"}" == (Err NoDelivery, Ok (Err NoDelivery))

--| What our reader makes of `text` in answer to `method`: the status and body,
--| or why not.
def readBack (method: Method) (text: Text): Text :=
  match Answer.of { to = ratesAt, request = Http.Test.request method "/" Bytes.empty } text.utf8 with
    | Answered response => shown response
    | Unfinished => "unfinished"
    | Unreadable why => why

test "the server's own bytes, read back: the status and body as they were, and the framing headers besides" :=
  let sent := Rates.routes.answer (Http.Test.get "/rates/IV27%204AA")
  let bytes := sent.toBytes (method := Get) (close := True)
  match Answer.of { to = ratesAt, request = Http.Test.get "/" } bytes with
    | Answered response =>
      (response.status, response.body) == (sent.status, sent.body)
        ∧ response.headers.entries.map (.name) == ["content-type", "content-length", "connection"]
    | _ => False

test "the reader, on what is allowed" :=
  [
    readBack Get "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi",
    readBack Get "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n\r\n",
    readBack Method.Head "HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\n",
    readBack Get "HTTP/1.1 204 No Content\r\n\r\n",
    readBack Get "HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nh"
  ]
    == ["200 hi", "200 hi", "200 ", "204 ", "unfinished"]

test "the reader, on what is refused" :=
  [
    readBack Get "HTTP/1.1 200 OK\r\n\r\nhi",
    readBack Get "HTTP/1.1 200 OK\r\ncontent-length: 2\r\ntransfer-encoding: chunked\r\n\r\n",
    readBack Get "HTTP/1.1 200 OK\r\ncontent-length: 9999999\r\n\r\n",
    readBack Get "HTTP/1.1 200 OK\r\ncontent-encoding: gzip\r\ncontent-length: 2\r\n\r\nhi",
    readBack Get "HTTP/2 200\r\n\r\n"
  ]
    == ["the answer doesn't say where it ends", "both Content-Length and Transfer-Encoding",
      "the body is over 1048576 bytes", "the answer is compressed, which wasn't asked for",
      "the answer doesn't start with HTTP/1.1 and a status"]

def main(): {IO} () :=
  let _ := peers.map (peer =>
    let (answer, millis) := peer.quoted
    IO.print "${peer.name}: ${answer} (${millis} ms)")
  ()
