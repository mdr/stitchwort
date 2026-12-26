import Http.Unanswered (BadCall, NotSent, NoAnswer, Unreadable)
import Net.Received (Arrived, Closed, TimedOut)

--| [`Http.Client.overNet`]: a program's [`Http.Client`] calls sent over the
--| network.
--|
--|   import Std (Clock, Http, IO, Net, SafeNat, Text)
--|   import Std.Http (Client, Origin, Path, Problem)
--|   import Std.Http.Method (Get)
--|
--|   @[json]
--|   type Repo = { name: Text, stars: SafeNat }
--|
--|   def tracker: Origin := Origin.of "http://tracker.internal:8080"
--|
--|   def shown (): {Client, IO} () :=
--|     match Client.call Get tracker (Path.from "repos" |> .at "wort").path () Repo with
--|       | Ok repo => IO.print "${repo.name}: ${repo.stars}"
--|       | Err problem => IO.print "${problem}"
--|
--|   def main(): {IO} () := Net.real (() => Clock.real (() => Client.overNet shown))
--|
--| The handler makes no network or clock of its own: it uses the program's,
--| so that `main` has one of each, for this, a server and a database alike
--| ([`Http.serveWith`] and [`Sql.overPostgres`] go inside or outside it as
--| they come), and a test has scripted ones ([`Http.Test.scripted`]).
--|
--| **One call.** A connection is made, the request sent with
--| `connection: close`, the whole answer received, and the connection closed.
--| None is kept for the next call, no call is sent twice, and one ends
--| before the next begins.
--|
--| **Time.** The call's `within` is one limit over all of it: finding the
--| name, connecting, sending and receiving. Connecting gets 2 seconds of it
--| at most, so that a machine that isn't there is soon found out. A server
--| that sends a byte every few seconds is cut off at the limit like one that
--| sends nothing. A `within` longer than a day is a day.
--|
--| **What went wrong.** A call that can't be written as a request
--| ([`Http.Call.fault`]) is a `BadCall`, and connects to nobody. `NotSent` is
--| that no connection was made, so nothing can have reached the other side.
--| From the first byte sent it is `NoAnswer` when the time ran out or the
--| connection was lost before a whole answer had come, and `Unreadable` when
--| what came isn't a response as [`Http.readResponse`] reads one, or is over
--| a limit (32 KiB of headers on 100 lines, and the call's `mostBody`).
--|
--| **An answer before the whole request.** A server may refuse a long body
--| from the headers alone, with a 413 say, and read no more. So what arrives
--| is read while the request is still being sent. From an answer's headers on,
--| if its status is 300 or over, no more of the request is sent: the server
--| has decided without the rest. With any other answer the sending goes on to
--| its end, or to the time limit, since the server may be acting on what it
--| still reads; the answer then stands, whatever became of the rest. When the
--| request can't be sent to its end, whatever has arrived by then is read,
--| and if it is a whole answer it is the answer. The connection is closed
--| after every answer, so none is used again with part of a request on it.
--|
--| **Not over `https` yet.** A call to an `https` origin is a `BadCall`; it
--| is never sent unprotected instead. Over `http` anybody on the way can read
--| the request and the answer, and change them.
-- docs/proposals/http-client.md §2, §5, §6. Watching for an answer while
-- sending is RFC 9112 §9.5; going on after one that doesn't refuse is RFC 9110
-- §7.5; the line at 300 is curl's (`http_on_response` in its lib/http.c).

--| What stops the call from being written as a request, or `None`. Of these a
--| typed call ([`Http.Client.call`]) can have an `https` origin, and a
--| control character, such as a line end, in a text hole of its path; a call
--| made by hand can have any. An empty segment, `.` or `..` would make the
--| address another one: `["repos", ""]` is the list and not a repo. A slash
--| at the end that was meant is in the call's target
--| ([`Http.Call.written`]). A line end in the query is harmless, since it
--| goes as `%0A`.
def Http.Call.fault (call: Http.Call): Option Text :=
  let isControl := (char: Char) => char.toNat < 32 ∨ char.toNat == 127 ∨ Http.breaksLine char
  let method := call.request.method.name
  let path := call.request.path
  let segments := if call.written.isSome ∧ path.last == Some "" then path.dropRight 1 else path
  if call.to.secure then Some "its origin is https, and calls can be sent to http ones only, so far"
  else if method == "" ∨ ¬method.utf8.toList.all Http.Wire.isToken then Some "the method isn't a method's name"
  else if method == "CONNECT" then Some "CONNECT is for proxies, and isn't sent"
  else if ¬segments.all Http.Link.isSegment then Some "the path has an empty segment, `.` or `..`"
  else if call.request.path.any (.any isControl) then Some "the path has a control character"
  else None

--| The request's bytes: [`Http.Call.onWire`], with the call's own spelling of
--| the address if it has one ([`Http.Call.written`]), asking for an answer that
--| isn't packed (`accept-encoding: identity`, in place of any it had), and
--| for the connection to close after it.
def Http.Call.toBytes (call: Http.Call): Bytes :=
  let request := call.onWire
  let others := request.headers.entries.filter (.name != "accept-encoding")
  let plain := { request | headers = { entries = others ++ [Http.Header.of "accept-encoding" "identity"] } }
  plain.toBytes (close := True) (target := call.written)

--| Where the call connects to. An IPv6 address is written in brackets in
--| an origin and without them here.
def Http.Call.address (call: Http.Call): Net.Address :=
  let host := (call.to.host.stripPrefix "[").flatMap (.stripSuffix "]") |> .getOr call.to.host
  { host, port = call.to.port }

--| The most of a call's time that connecting may take.
def Http.Client.connectWithin: Duration := Duration.ofSeconds 2

--| An error of `Net`'s in words, for a log.
def Http.Client.why: (error: Net.Error) → Text
  | Net.Error.NoSuchName => "no address was found for the name"
  | Net.Error.Refused => "connection refused"
  | Net.Error.TimedOut => "no connection was made in time"
  | Net.Error.TooMany => "too many connections are open"
  | Net.Error.PeerGone => "the connection was lost"
  | Net.Error.TooSlow => "the other side didn't take the request in time"
  | Net.Error.Other why => why
  | _ => "the connection is closed"

--| What a reader that has finished says: the response, or that what came
--| can't be read as one.
def Http.Client.readBy (reader: Http.ResponseReader) (read: Result Http.Response Text):
    Result Http.Response Http.Unanswered :=
  read.mapError (why => Unreadable why reader.seen)

--| Receives until the reader has finished, the other side has closed, or
--| `Clock.elapsed` reaches `deadline`, in microseconds. `fuel` is how many
--| pieces may come: with a byte in each, as many as the reader takes
--| ([`Http.ResponseReader.most`]).
@[tailrec]
def Http.Client.receive (socket: Socket) (within: Duration) (deadline: Nat) (reader: Http.ResponseReader):
    (fuel: Nat) → {Net, Clock} Result Http.Response Http.Unanswered
  | 0 => Err (Unreadable "the answer had no end" reader.seen)
  | Succ fuel =>
    let late := "no whole answer within ${within.toMillis} ms"
    match reader.finished with
      | Some read => Http.Client.readBy reader read
      | None =>
        let now := (Clock.elapsed ()).toMicros
        if deadline ≤ now then Err (NoAnswer late)
        else
          match Net.receive (socket, Duration.ofMicros (deadline - now)) with
            | Ok (Arrived bytes) => Http.Client.receive socket within deadline (reader.feed bytes) fuel
            | Ok Closed => reader.closed.mapError NoAnswer
            | Ok TimedOut => Err (NoAnswer late)
            | Err error => Err (NoAnswer (Http.Client.why error))

--| The answer that has arrived already, if it is whole or can't be read:
--| nothing is waited for.
@[tailrec]
def Http.Client.arrived (socket: Socket) (reader: Http.ResponseReader):
    (fuel: Nat) → {Net} Option (Result Http.Response Http.Unanswered)
  | 0 => None
  | Succ fuel =>
    match reader.finished with
      | Some read => Some (Http.Client.readBy reader read)
      | None =>
        match Net.receive (socket, Duration.ofMicros 0) with
          | Ok (Arrived bytes) => Http.Client.arrived socket (reader.feed bytes) fuel
          | Ok Closed => reader.closed.toOption.map Ok
          | _ => None

--| Whether what `reader` has read makes the rest of the request pointless:
--| the headers of an answer that isn't a success, or what is no answer.
def Http.Client.decided (reader: Http.ResponseReader): Bool := match reader.status with
  | Some status => 300 ≤ status.code
  | None => reader.finished.isSome

--| Sends `request`, what is left of the call's bytes, and receives the
--| answer, reading what arrives meanwhile (the notes above say when that
--| ends the sending). `fuel` is as for [`Http.Client.receive`].
@[tailrec]
def Http.Client.sendAndReceive (socket: Socket) (within: Duration) (deadline: Nat)
    (request: Bytes) (reader: Http.ResponseReader):
    (fuel: Nat) → {Net, Clock} Result Http.Response Http.Unanswered
  | 0 => Err (Unreadable "the answer had no end" reader.seen)
  | Succ fuel =>
    let left := Duration.ofMicros (deadline - (Clock.elapsed ()).toMicros)
    match reader.finished with
      | Some read =>
        -- A success before the end: the server may still want the rest.
        let _ := Net.send (socket, [request], left)
        Http.Client.readBy reader read
      | None =>
        match Net.sendWatching (socket, [request], left) with
          | Err error => (Http.Client.arrived socket reader fuel).getOr (Err (NoAnswer (Http.Client.why error)))
          | Ok Net.Sent.Whole => Http.Client.receive socket within deadline reader fuel
          | Ok (Net.Sent.Part taken) =>
            let rest := request.drop taken
            match Net.receive (socket, Duration.ofMicros 0) with
              | Ok (Arrived bytes) =>
                let read := reader.feed bytes
                if Http.Client.decided read then Http.Client.receive socket within deadline read fuel
                else Http.Client.sendAndReceive socket within deadline rest read fuel
              | Ok Closed => reader.closed.mapError NoAnswer
              | Ok TimedOut => Http.Client.sendAndReceive socket within deadline rest reader fuel
              | Err error => Err (NoAnswer (Http.Client.why error))

--| Sends the call on a connection of its own, and receives the answer.
def Http.Client.exchange (call: Http.Call): {Net, Clock} Result Http.Response Http.Unanswered := match call.fault with
  | Some why => Err (BadCall why)
  | None =>
    let within := Duration.ofMicros (Nat.min call.within.toMicros (Duration.ofDays 1).toMicros)
    let deadline := (Clock.elapsed ()).toMicros + within.toMicros
    let connecting := Duration.ofMicros (Nat.min within.toMicros Http.Client.connectWithin.toMicros)
    match Net.connect (call.address, connecting) with
      | Err error => Err (NotSent (Http.Client.why error))
      | Ok socket =>
        let now := (Clock.elapsed ()).toMicros
        let answer :=
          if deadline ≤ now then Err (NotSent "no time was left once connected")
          else
            let limits := { Http.Limits.default | body = call.mostBody }
            let reader := Http.ResponseReader.start call.request.method (limits := limits)
            let fuel := Http.ResponseReader.most limits
            Http.Client.sendAndReceive socket within deadline call.toBytes reader fuel
        Net.close socket
        answer

--| Runs `prog` with its calls sent over the network, each on a connection of
--| its own and within its own time limit (the notes above say how, and
--| what each failure means):
--| `Net.real (() => Clock.real (() => Client.overNet prog))` in a `main`.
--|
--| For a service it goes round the server, as any handler of an ability the
--| routes use does: `Client.overNet (() => Http.serveWith respond)`. The
--| service answers nobody else while it waits, and when it is asked to stop
--| it finishes the call it is in first, so a `within` past the server's own
--| `stopTime` (8 seconds) can turn a stop into a kill. Two services that
--| call each other to answer one request wait for each other until the
--| limit.
def Http.Client.overNet (prog: () → {Http.Client, Net, Clock | e} a): {Net, Clock | e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send call, resume => resume (Http.Client.exchange call)

--| A call that has a fault ([`Http.Call.fault`]) is a `BadCall` and connects
--| to nobody, whatever is on the network: no peer is reached.
theorem Http.Client.faultySendsNothing ∀ (call: Http.Call) (why: Text)
    (fault: call.fault = Some why)
    (at: Instant) (faults: Net.Faults) (peers: List (List Net.Step)):
    Clock.fixed at (() => Net.scriptedTimed faults peers (() => Http.Client.overNet (() => Http.Client.send call)))
      = (Err (BadCall why), []) :=
  rewrite fault

--| A call to an `https` origin has one, so it is never sent unprotected.
theorem Http.Call.secureFault ∀ (call: Http.Call)
    (secure: call.to.secure = True):
    call.fault = Some "its origin is https, and calls can be sent to http ones only, so far" :=
  rewrite secure

-- Tests, against scripted peers: no network.

--| What a call came to on a scripted network, in a line; how long it took on
--| the test's clock, in milliseconds; and the peers it reached.
type Http.Tests.OverNet.Ran = {
  said: Text,
  millis: Nat,
  peers: List Net.Caller
}

def Http.Tests.OverNet.run (peers: List (List Net.Step)) (call: Http.Call) (faults: Net.Faults := Net.Faults.none):
    Http.Tests.OverNet.Ran :=
  let ((result, after), millis) := Clock.fixed (Instant.ofSeconds 0) (() =>
    let ran := Net.scriptedTimed faults peers (() => Http.Client.overNet (() => Http.Client.send call))
    (ran, (Clock.elapsed ()).toMillis))
  let said := match result with
    | Ok response => "${response.status} ${response.body.toTextLossy}"
    | Err (BadCall why) => "can't be sent: ${why}"
    | Err (NotSent why) => "not sent: ${why}"
    | Err (NoAnswer why) => "no answer: ${why}"
    | Err (Unreadable why status) => "${status.map (.code)} unreadable: ${why}"
  { said, millis, peers = after }

def Http.Tests.OverNet.get: Http.Call :=
  { to = Http.Origin.of "http://localhost:8080/v2", request = Http.Test.get "/items/a?key=1" }

def Http.Tests.OverNet.hi: Bytes := "HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi".utf8

--| Each byte after a wait of `gap`.
def Http.Tests.OverNet.dribbled (gap: Duration) (bytes: Bytes): List Net.Step :=
  (Net.Step.inPieces 1 bytes).flatMap (step => [Net.Step.Waits gap, step])

test "Http.Client.overNet: the request's bytes, where it connects to, and the connection closed after the answer" :=
  let ran := Http.Tests.OverNet.run [[Net.Step.Says Http.Tests.OverNet.hi]] Http.Tests.OverNet.get
  (ran.said, ran.millis) == ("200 hi", 0)
    ∧ ran.peers.map (peer => (peer.heard, peer.open, peer.connectedTo))
      == [
        (
          "GET /v2/items/a?key=1 HTTP/1.1\r\nhost: localhost:8080\r\nuser-agent: stitchwort\r\naccept-encoding: identity\r\nconnection: close\r\n\r\n",
          False,
          Some { host = "localhost", port = 8080 }
        )
      ]

test "Http.Client.overNet: a typed call's headers on the wire, the program's user-agent for ours, and its limit on the body" :=
  let api := Http.Origin.of "http://localhost:8080"
  let prog := () =>
    Http.Client.signedIn api (Std.Secret.of "k3y") (header := "x-api-key") (() =>
      Http.Client.withHeaders api [("user-agent", "acme-shop"), ("x-version", "3")] (() =>
        Http.Client.callWhole Http.Method.Post api
          (Http.Path.from "a").path
          ()
          (mostBody := 1)
          (headers := [("idempotency-key", "k-1")])))
  let (answer, peers) := Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed Net.Faults.none [[Net.Step.Says Http.Tests.OverNet.hi]] (() => Http.Client.overNet prog))
  peers.map (.heard)
    == ["POST /a HTTP/1.1\r\nhost: localhost:8080\r\nx-api-key: k3y\r\nidempotency-key: k-1\r\nuser-agent: acme-shop\r\nx-version: 3\r\naccept-encoding: identity\r\ncontent-length: 0\r\nconnection: close\r\n\r\n"]
    ∧ "${answer}" == "Err (POST http://localhost:8080/a: 200, and the answer doesn't read: the body is over 1 bytes)"

test "Http.Client.overNet: a body's length is sent, for a POST with none too, and the call's own framing headers aren't" :=
  let sent := (request: Http.Request) =>
    let ran := Http.Tests.OverNet.run [[Net.Step.Says Http.Tests.OverNet.hi]] { Http.Tests.OverNet.get |
      to = Http.Origin.of "http://[::1]",
      request
    }
    ran.peers.map (peer => (peer.heard, peer.connectedTo.map (.host)))
  let own :=
    (Http.Test.postText "/a" "").withHeader "content-length" "7"
      |> .withHeader "connection" "keep-alive"
      |> .withHeader "accept-encoding" "gzip"
  let rest := "accept-encoding: identity\r\ncontent-length:"
  (sent own).map (.snd) == [Some "::1"]
    ∧ (sent own).all (one =>
      one.fst.contains "${rest} 0\r\nconnection: close\r\n\r\n"
        ∧ ¬one.fst.contains "keep-alive"
        ∧ ¬one.fst.contains "7"
        ∧ one.fst.contains "host: [::1]\r\n")
    ∧ (sent (Http.Test.postText "/a" "hey")).all (.fst.endsWith "${rest} 3\r\nconnection: close\r\n\r\nhey")

test "Http.Client.overNet: an answer in pieces, one until the close, and an interim one first" :=
  let said := (steps: List Net.Step) => (Http.Tests.OverNet.run [steps] Http.Tests.OverNet.get).said
  [
    said (Net.Step.inPieces 1 Http.Tests.OverNet.hi),
    said
      (Net.Step.inPieces 7
          "HTTP/1.1 201 Created\r\ntransfer-encoding: chunked\r\n\r\n2\r\nhi\r\n1\r\n!\r\n0\r\n\r\n".utf8),
    said [Net.Step.Says "HTTP/1.1 200 OK\r\n\r\nhi".utf8, Net.Step.Says " you".utf8, Net.Step.HangsUp],
    said [Net.Step.Says "HTTP/1.1 100 Continue\r\n\r\n".utf8, Net.Step.Says Http.Tests.OverNet.hi]
  ]
    == ["200 hi", "201 hi!", "200 hi you", "200 hi"]

test "Http.Client.overNet: silence, a stall and a byte every second are each cut off at the call's limit, and not later" :=
  let ran := (steps: List Net.Step) =>
    let one := Http.Tests.OverNet.run [steps] { Http.Tests.OverNet.get | within = Duration.ofMillis 4500 }
    (one.said, one.millis, one.peers.map (.open))
  let late := ("no answer: no whole answer within 4500 ms", 4500, [False])
  ran [] == late
    ∧ ran [Net.Step.Says "HTTP/1.1 200 OK\r\ncontent-le".utf8] == late
    ∧ ran [Net.Step.Says "HTTP/1.1 200 OK\r\n\r\nhi".utf8] == late
    ∧ ran (Http.Tests.OverNet.dribbled (Duration.ofSeconds 1) Http.Tests.OverNet.hi) == late
    ∧ (ran (Http.Tests.OverNet.dribbled (Duration.ofMillis 100) Http.Tests.OverNet.hi)).fst == "200 hi"

test "Http.Client.overNet: a peer that hangs up or resets, at any point, is no answer" :=
  let said := (steps: List Net.Step) => (Http.Tests.OverNet.run [steps] Http.Tests.OverNet.get).said
  [
    said [Net.Step.HangsUp],
    said [Net.Step.Says "HTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\nhi".utf8, Net.Step.HangsUp],
    said [Net.Step.Resets],
    said [Net.Step.Says "HTTP/1.1 200 OK\r\n\r\nhi".utf8, Net.Step.Resets],
    said [Net.Step.Says "<html>\r\n".utf8]
  ]
    == ["no answer: the other side closed the connection without answering",
      "no answer: the other side closed the connection part-way through its answer",
      "no answer: the connection was lost", "no answer: the connection was lost",
      "None unreadable: the answer doesn't start with HTTP/1.1 or HTTP/1.0"]

test "Http.Client.overNet: no connection is not sent, and costs two seconds at most, or the call's limit if that is less" :=
  let ran := (error: Net.Error) (within: Duration) =>
    let one :=
      Http.Tests.OverNet.run
        [[Net.Step.Says Http.Tests.OverNet.hi]]
        { Http.Tests.OverNet.get | within }
        (faults := { Net.Faults.none | connect = [error] })
    (one.said, one.millis, one.peers.length)
  [
    ran Net.Error.Refused (Duration.ofSeconds 5),
    ran Net.Error.NoSuchName (Duration.ofSeconds 5),
    ran Net.Error.TimedOut (Duration.ofSeconds 5),
    ran Net.Error.TimedOut (Duration.ofSeconds 1),
    ran Net.Error.Refused (Duration.ofSeconds 0)
  ]
    == [
      ("not sent: connection refused", 0, 0),
      ("not sent: no address was found for the name", 0, 0),
      ("not sent: no connection was made in time", 2000, 0),
      ("not sent: no connection was made in time", 1000, 0),
      ("not sent: no connection was made in time", 0, 0)
    ]

test "Http.Client.overNet: a request that may have gone in part is no answer, and isn't sent again" :=
  let ran := (error: Net.Error) =>
    let one :=
      Http.Tests.OverNet.run [[], []] Http.Tests.OverNet.get (faults := { Net.Faults.none | send = Some error })
    (one.said, one.millis, one.peers.map (.open))
  [ran Net.Error.TooSlow, ran Net.Error.PeerGone]
    == [
      ("no answer: the other side didn't take the request in time", 5000, [False]),
      ("no answer: the connection was lost", 0, [False])
    ]

test "Http.Client.overNet: an answer that came before the whole request was sent is the answer, if it is whole" :=
  let ran := (error: Net.Error) (steps: List Net.Step) =>
    let one := Http.Tests.OverNet.run [steps] Http.Tests.OverNet.get (faults := { Net.Faults.none | send = Some error })
    (one.said, one.millis, one.peers.map (.open))
  let early := "HTTP/1.1 413 Too Large\r\ncontent-length: 2\r\n\r\nno".utf8
  let lost := ("no answer: the connection was lost", 0, [False])
  [
    ran Net.Error.PeerGone [Net.Step.Says early, Net.Step.Resets],
    ran Net.Error.PeerGone (Net.Step.inPieces 9 early),
    ran Net.Error.TooSlow [Net.Step.Says early],
    ran Net.Error.PeerGone [Net.Step.Says "HTTP/1.1 413 \r\n\r\nno".utf8, Net.Step.HangsUp],
    ran Net.Error.PeerGone [Net.Step.Says "HTTP/1.1 413 \r\n\r\nno".utf8, Net.Step.Resets],
    ran Net.Error.PeerGone [Net.Step.Says (early.take 40), Net.Step.HangsUp],
    ran Net.Error.PeerGone [Net.Step.Waits (Duration.ofMillis 1), Net.Step.Says early]
  ]
    == [
      ("413 no", 0, [False]),
      ("413 no", 0, [False]),
      ("413 no", 5000, [False]),
      ("413 no", 0, [False]),
      lost,
      lost,
      lost
    ]

test "Http.Client.overNet: a server that takes only the headers: a refusal is the answer at once, and a success once the rest can't go" :=
  let ran := (steps: List Net.Step) =>
    let one :=
      Http.Tests.OverNet.run
        [steps]
        { Http.Tests.OverNet.get | request = Http.Test.postText "/a" ("x".repeat 500) }
        (faults := { Net.Faults.none | room = Some 300 })
    (one.said, one.millis, one.peers.map (peer => (peer.heard.length, peer.open)))
  let soon := Net.Step.Waits (Duration.ofMillis 40)
  let says := (text: Text) => Net.Step.Says text.utf8
  let took := [(300, False)]
  [
    ran [soon, says "HTTP/1.1 413 Too Large\r\ncontent-length: 2\r\n\r\nno"],
    ran [soon, says "HTTP/1.1 413 Too Large\r\ncontent-length: 2\r\n\r\n", soon, says "no", Net.Step.HangsUp],
    ran [says "HTTP/1.1 100 Continue\r\n\r\n", soon, says "HTTP/1.1 413 \r\n\r\nno", Net.Step.HangsUp],
    ran [soon, says "<html>\r\n"],
    ran [soon, Net.Step.HangsUp],
    ran [soon, says "HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi"],
    ran []
  ]
    == [
      ("413 no", 40, took),
      ("413 no", 80, took),
      ("413 no", 40, took),
      ("None unreadable: the answer doesn't start with HTTP/1.1 or HTTP/1.0", 40, took),
      ("no answer: the other side closed the connection without answering", 40, took),
      ("200 hi", 5000, took),
      ("no answer: the other side didn't take the request in time", 5000, took)
    ]

test "Http.Client.overNet: an answer that came and can't be read, with its status: too long, packed, or its chunks broken" :=
  let said := (after: Text) =>
    (Http.Tests.OverNet.run
      [[Net.Step.Says "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 503 Down\r\n${after}".utf8]]
      { Http.Tests.OverNet.get | mostBody = 2 }).said
  [
    said "content-length: 3\r\n\r\nno!",
    said "content-encoding: gzip\r\ncontent-length: 2\r\n\r\nno",
    said "transfer-encoding: chunked\r\n\r\n3\r\nno!\r\n0\r\n\r\n",
    said "transfer-encoding: chunked\r\n\r\n2\r\nno\r\n0\r\na : b\r\n\r\n",
    said "a : b\r\n\r\n"
  ].all
    (.startsWith "Some 503 unreadable: ")

test "Http.Client.overNet: a body over the call's limit can't be read, and one at it is read" :=
  let said := (mostBody: Nat) (steps: List Net.Step) =>
    (Http.Tests.OverNet.run [steps] { Http.Tests.OverNet.get | mostBody }).said
  let open := [Net.Step.Says "HTTP/1.1 200 OK\r\n\r\nhi!".utf8]
  [said 2 [Net.Step.Says Http.Tests.OverNet.hi], said 1 [Net.Step.Says Http.Tests.OverNet.hi], said 2 open]
    == ["200 hi", "Some 200 unreadable: the body is over 1 bytes", "Some 200 unreadable: the body is over 2 bytes"]

test "Http.Client.overNet: an https origin, and a call made by hand that is no request, connect to nobody" :=
  let get := Http.Tests.OverNet.get
  let asking := (request: Http.Request) => { get | request }
  let calls: List Http.Call := [
    { get | to = Http.Origin.of "https://localhost" },
    asking { get.request | path = ["repos", ""] },
    asking { get.request | path = ["repos", "..", "admin"] },
    asking { get.request | path = ["."] },
    asking { get.request | path = ["a\r\nx: y"] },
    asking { get.request | method = Http.Method.Other "GET / HTTP/1.1\r\nx:" },
    asking { get.request | method = Http.Method.Other "" },
    asking { get.request | method = Http.Method.Other "CONNECT" }
  ]
  calls.map (call =>
    let ran := Http.Tests.OverNet.run [[Net.Step.Says Http.Tests.OverNet.hi]] call
    (ran.said, ran.peers.length))
    == [
      ("can't be sent: its origin is https, and calls can be sent to http ones only, so far", 0),
      ("can't be sent: the path has an empty segment, `.` or `..`", 0),
      ("can't be sent: the path has an empty segment, `.` or `..`", 0),
      ("can't be sent: the path has an empty segment, `.` or `..`", 0),
      ("can't be sent: the path has a control character", 0),
      ("can't be sent: the method isn't a method's name", 0),
      ("can't be sent: the method isn't a method's name", 0),
      ("can't be sent: CONNECT is for proxies, and isn't sent", 0)
    ]

--| The first line of each request that `prog` sends, its peers saying these.
def Http.Tests.OverNet.asked (says: List Text) (prog: () → {Http.Client} a): List Text :=
  let (_, peers) := Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed Net.Faults.none (says.map (text => [Net.Step.Says text.utf8])) (() => Http.Client.overNet prog))
  peers.map (peer => (peer.heard.split '\r').head)

test "Http.Client.overNet: a next page's address goes as the server wrote it" :=
  let page := (link: Text) => "HTTP/1.1 200 OK\r\n${link}content-length: 2\r\n\r\n[]"
  let api := Http.Origin.of "http://a.example/v2"
  Http.Tests.OverNet.asked
    [page "link: <http://a.example/v2/items/?q=foo+bar&raw&t=a:b/c,d%2F>; rel=next\r\n", page ""]
    (() => Http.Client.linkedPages (most := 5) api (Http.Path.from "items").path () (List Text) id)
    == ["GET /v2/items HTTP/1.1", "GET /v2/items/?q=foo+bar&raw&t=a:b/c,d%2F HTTP/1.1"]

test "Http.Client.overNet: a path that says it ends in a slash, and a line end in a query's value as %0A" :=
  let api := Http.Origin.of "http://a.example/v2"
  let path := Http.Path.from "items" |> .slash |> .query (Http.Hole.text "after")
  Http.Tests.OverNet.asked ["HTTP/1.1 204 \r\n\r\n"] (() =>
    Http.Client.callWhole Http.Method.Get api path (Some "a\nb"))
    == ["GET /v2/items/?after=a%0Ab HTTP/1.1"]

test "Http.Client.overNet: a service that calls another for its caller, over one network, and is there for the next" :=
  let respond := (request: Http.Request) =>
    match Http.Client.send { Http.Tests.OverNet.get | request = { request | headers = Http.Headers.empty } } with
      | Ok answer => answer
      | Err _ => Http.refuse Http.Status.badGateway "down" "the other side isn't answering"
  let caller := [Net.Step.Says "GET /items HTTP/1.1\r\nHost: a\r\n\r\n".utf8, Net.Step.HangsUp]
  let ran := Http.Test.scripted [caller, [], caller, [Net.Step.Says Http.Tests.OverNet.hi]] (() =>
    Http.Client.overNet (() => Http.Test.serve respond))
  ran.statuses == ["HTTP/1.1 502 Bad Gateway", "HTTP/1.1 200 OK"]
    ∧ ran.called.length == 2
    ∧ ran.elapsed == Duration.ofSeconds 5
    ∧ ran.ended == Ok ()
