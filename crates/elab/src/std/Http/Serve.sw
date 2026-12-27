import Http.Reading (More, Complete, Refused)
import Http.Reader.Stage (AtHead, InLength, InChunks)

--| `Http.serve`: a service on a port.
--|
--|   -- … the program's own `routes`
--|
--|   def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes
--|
--| It listens, and then for ever: takes one connection, reads one request
--| from it ([`Http.read`]) within a time limit for its first byte
--| (`settings.firstByteTime`, 5 seconds: one connection is served at a
--| time, so a client that connects and says nothing holds everyone else up
--| that long, and is then closed without an answer) and one for the whole
--| request (`settings.requestTime`, 30 seconds),
--| answers it as [`Http.outcome`] does, writes the answer and closes the
--| connection. One connection at a time, and one request a connection.
--|
--| Nothing a client does stops it. A request that isn't read is answered
--| with its refusal; a client that goes quiet part-way gets a 408 when the
--| time is up; one that hangs up, is reset or stops reading is closed and
--| forgotten; a handler that fails is a 500. The loop ends only when the
--| listener is told to stop.
--|
--| **Stopping.** A service is stopped with a signal: `docker stop` and
--| `kill` send SIGTERM, Ctrl-C sends SIGINT; SIGHUP and SIGQUIT do the
--| same. On the first, it takes no more connections, finishes the request
--| it has (the answer written and the connection closed in stages, as
--| ever), and `Http.serve` returns, so `main` ends with status 0 and
--| everything printed written out. It has
--| `settings.stopTime` for that, 8 seconds, under the 10 that `docker stop`
--| allows; when that is up, or on a second signal, it is ended as a signal
--| always ended it (status 143 for SIGTERM), whatever a client is doing.
--| Connections waiting that were never accepted are refused.
--|
--| **A body the client asks about first.** `curl` sends `Expect:
--| 100-continue` with a body over 1 MiB, and waits a moment before the body.
--| When the head alone refuses the request (413 for the length it declares,
--| 400 for a malformed one), the client gets that answer and never sends the
--| body; otherwise it is told `100 Continue` and the body is read (RFC 9110
--| §10.1.1). The route isn't looked at before the body has come. Another
--| expectation is a 417.
--|
--| A slow client doesn't cost the service its clean end. Once asked to
--| stop, a request still arriving has a quarter of `stopTime` more to
--| finish arriving, however much of `requestTime` it had left: then it is
--| answered 408 like any late request, and a connection that has sent
--| nothing is closed. The loop looks for the stop every quarter of
--| `stopTime` while it reads, so half is gone at most before the answer
--| is written. From when the stop is seen the conversation has half of
--| `stopTime` in all: the answer is written within what is left of that,
--| not `sendTime`, and the drain ends there too, so a client who won't
--| take the answer is left. A write that had already begun when the signal
--| came goes on, and has until `stopTime` is up ([`Net.send`]'s own rule),
--| so an answer the client can still take by then is finished. What can
--| still run past the limit is a handler. When one does,
--| the program says which route it was still answering as it is ended:
--| `asked to stop 8s ago, and still answering GET /zones/{id: Nat}: ended`
--| on the error stream.
--|
--| It prints `stopped` when it has stopped cleanly.
--|
--| After an answer the connection is closed in stages (RFC 9112 §9.6): the
--| server says it will send no more, reads and drops what the client is
--| still sending, for a second or 256 KiB at most, and only then closes.
--| Closed at once with the client's bytes unread, the connection would be
--| reset, and the client could lose the answer before reading it. A client
--| that goes on sending past those limits is reset all the same, and on
--| macOS and the BSDs a reset throws away what the client hasn't read
--| yet: one that sends for over a second after its answer and reads late
--| loses the answer there.
--|
--| Every response it sends carries a `date` header, the time it was written
--| ([`Http.Response.dated`], RFC 9110 §6.6.1), unless the handler set one.
--| `routes.answer` in a test adds none: it has no clock.
--|
--| It prints one line when it is listening, one when it has stopped, and
--| one for each failure and each refusal of 500 or more, with the reason,
--| which the client is never sent.
--| Nothing else. The path in that
--| line is percent-encoded again, so nothing a client puts in an address
--| can look like a line of the service's own. The line leaves out the query
--| and the headers, where tokens travel; the reason is the handler's own
--| text, so a failure's message shouldn't quote a secret (a [`Secret`] prints
--| as `***` there).
--|
--| **What the service never sees.** Some requests are answered before the
--| service is called: 400 for one that isn't well formed, 413, 414 and 431
--| for one too long, 408 for one that didn't arrive in time, 417, 501 and
--| 505. `unread` is told of each, so that a service's log can have them:
--|
--|   Http.serve routes (unread := refused => IO.print refused.line)
--|
--| prints `413 POST /parcels: the body is over 1048576 bytes`. It gets an
--| [`Http.Unread`]: the status, the reason the client is sent, and the
--| method and the path, where the request's first line could be read. The
--| reasons are the library's own sentences and quote nothing of the
--| request. `unread` runs before the
--| answer is written, and if it fails, that is ignored. Without it nothing is
--| said of these requests. A connection that is closed without an answer
--| (it sent nothing, or hung up) isn't among them.
-- docs/proposals/first-service.md step 6; the loop is over `Net`
-- (docs/proposals/net.md) and is tested against `Net.scripted`.

--| What a request asked for, as far as its first line says: the method and
--| the path's segments, decoded. The query, where tokens travel, is left out.
type Http.Asked = { method: Http.Method, path: List Text }

--| The method and the path, for a line of the service's own: `GET
--| /zones/3`. The path is percent-encoded again, so nothing a client puts
--| in an address can look like the rest of the line.
def Http.Asked.line (asked: Http.Asked): Text :=
  "${asked.method.name} ${Http.Link.text { segments = asked.path, query = [] }}"

--| A request that was answered before the service was called, as `unread` of
--| [`Http.serve`] is told of it: the status it was answered with, the reason
--| the client was sent, and what it asked for. `asked` is `None` where the
--| first line hadn't arrived whole, or has no method and address that can be
--| read.
type Http.Unread = {
  status: Http.Status,
  reason: Text,
  asked: Option Http.Asked
}

--| The line for a log: `413 POST /parcels: the body is over 1048576 bytes`,
--| or without what it asked for, `408: the request didn't arrive in time`.
def Http.Unread.line (unread: Http.Unread): Text := match unread.asked with
  | Some asked => "${unread.status.code} ${asked.line}: ${unread.reason}"
  | None => "${unread.status.code}: ${unread.reason}"

--| What the first line of the request in `bytes` asks for, if the whole line
--| is there, within the limit, and its method and target are such as
--| [`Http.read`] takes. The version isn't looked at.
def Http.Wire.asked (limits: Http.Limits) (bytes: Bytes): Option Http.Asked :=
  let input := if bytes.startsWith Http.Wire.crlf then bytes.drop 2 else bytes
  let end <- (input.take (limits.requestLine + 1)).find 0 Http.Wire.crlf
  match (input.take end).split " ".utf8 with
    | [method, target, _] =>
      let visible := target.toList.all (byte => 33 ≤ byte.value ∧ byte.value ≤ 126 ∧ byte.value ≠ 35)
      if method.isEmpty ∨ target.isEmpty ∨ ¬visible ∨ ¬(method.toList.all Http.Wire.isToken) then None
      else
        let (path, _) <- Throw.toOption (() => Http.Wire.target (Http.Wire.originForm target).snd)
        let name <- method.toText
        Some { method = Http.Method.parse name, path }
    | _ => None

--| What the request being read asks for: from its head, or from its first
--| line while the head isn't all there or is refused.
def Http.Reader.asked (reader: Http.Reader): Option Http.Asked := match reader.stage with
  | AtHead _ _ => Http.Wire.asked reader.limits reader.joined
  | InLength head _ => Some { method = head.request.method, path = head.request.path }
  | InChunks head _ _ => Some { method = head.request.method, path = head.request.path }
  | _ => None

--| How long a server waits, and how much it reads.
type Http.Serve.Settings = {
  limits: Http.Limits := Http.Limits.default,
  requestTime: Duration := Duration.ofSeconds 30, -- for the whole request to arrive, from when the connection is taken
  firstByteTime: Duration := Duration.ofSeconds 5, -- for the request's first byte: a connection that says nothing for this long is closed without an answer; shorter than `requestTime` because nobody else is served meanwhile
  sendTime: Duration := Duration.ofSeconds 10,
  retryPause: Duration := Duration.ofMillis 100,
  drainTime: Duration := Duration.ofSeconds 1,
  drainBytes: Nat := 262144,
  stopTime: Duration := Duration.ofSeconds 8 -- once asked to stop, how long the request in hand has before the program is ended anyway; a request still arriving gets a quarter of it
}

--| A quarter of `settings.stopTime`, in microseconds: how often the loop
--| looks for a stop while it reads a request, and how much longer the
--| request has to arrive once one is seen; the conversation ends two
--| shares after it is seen ([`Http.Serve.stopEnd`]), so three at most
--| after the signal. Never under 10 ms, so a `stopTime` of nothing doesn't
--| make reading a busy loop.
def Http.Serve.stopShare (settings: Http.Serve.Settings): Nat := Nat.max (settings.stopTime.toMicros / 4) 10000

--| What the loop asks of whoever runs it, besides `Net`: the time of day
--| (for each response's `date`), how long the
--| program has run, a pause, and somewhere to print a line. They are
--| functions, not abilities of the loop's own, so that no handler of the
--| loop's is ever round a service's code: whatever a route handler
--| performs reaches the service's own handler.
--|
--| `unread` is told of each request that is answered without the service
--| having seen it, before the answer is written: one the reader refuses, or
--| that didn't arrive in time.
type Http.Serve.Host (r: Effect.Effects) = {
  now: () → {r} Instant,
  elapsed: () → {r} Duration,
  pause: Duration → {r} (),
  say: Text → {r} (),
  unread: Http.Unread → {r} () := _ => ()
}

--| An error of `Net`'s in words, for a line or a failure.
def Http.Serve.why: (error: Net.Error) → Text
  | Net.Error.PortInUse => "another program has the port"
  | Net.Error.NotAllowed => "this program isn't allowed that port"
  | Net.Error.Stopping => "the service is stopping"
  | Net.Error.PeerGone => "the caller has gone"
  | Net.Error.TooSlow => "the caller didn't take the bytes in time"
  | Net.Error.Stale => "the connection is closed"
  | Net.Error.TooMany => "too many connections are open"
  | Net.Error.NoSuchName => "no address was found for the name"
  | Net.Error.Refused => "nothing is listening there"
  | Net.Error.TimedOut => "no connection was made in time"
  | Net.Error.Other why => why

--| The address an interface listens at.
def Http.Serve.address: (reach: Net.Interface) → Text
  | Net.Interface.Loopback => "127.0.0.1"
  | Net.Interface.Everywhere => "0.0.0.0"

--| A request's method and path, for a line of the service's own:
--| `GET /zones/3`. The path is percent-encoded again, so nothing a client
--| puts in an address can look like the rest of the line. The query and the
--| headers, where tokens travel, are left out.
def Http.Serve.requestLine (request: Http.Request): Text :=
  ({ method = request.method, path = request.path }: Http.Asked).line

--| A line for a log about a request that was answered: the status, the
--| method and the path, how long it took, and of a refusal its code or of a
--| failure its reason:
--|
--| ```
--| 200 GET /zones/2 in 3 ms
--| 422 POST /quotes in 1 ms: weight_refused
--| 500 GET /zones/3 in 12 ms: the rate table is empty
--| ```
--|
--| The server prints a line for a 500 only. For one each, a service
--| written as a function runs its handlers in [`Http.outcome`] and prints
--| this:
--|
--| ```
--| import Std (Clock)
--|
--| -- … the program's own `routes`
--|
--| def logged (request: Http.Request): {Clock, IO} Http.Response :=
--|   let start := Clock.elapsed ()
--|   let outcome := Http.outcome routes.respond request
--|   IO.print "${Clock.now ()} ${outcome.line request ((Clock.elapsed ()).since start)}"
--|   outcome.response
--|
--| def main(): {IO, Fail, Partial} () := Clock.real (() => Http.serveWith logged)
--| ```
--|
--| The query, the headers and the bodies, where tokens and people's data
--| travel, are left out, and so is a refusal's message, which may quote
--| them. The path is there, percent-encoded: a service with a secret in a
--| path writes a line of its own. A failure's message is the program's or
--| the library's own text, as in the server's line.
def Http.Outcome.line (outcome: Http.Outcome) (request: Http.Request) (took: Duration): Text :=
  let why := outcome.failure.orElse outcome.refusal |> .orElse outcome.code
  let ending := (why.map (why => ": ${why}")).getOr ""
  "${outcome.response.status.code} ${Http.Serve.requestLine request} in ${took.toMillis} ms${ending}".showingDirection

--| Receives and drops what the caller still sends, until it hangs up or
--| is gone, the time by `host.elapsed` reaches `deadline` (in microseconds),
--| or `left` bytes have come.
def Http.Serve.drain (host: Http.Serve.Host r) (socket: Socket) (deadline left: Nat): {Net, Partial | r} () :=
  let now := (host.elapsed ()).toMicros
  if deadline ≤ now then ()
  else
    match Net.receive (socket, Duration.ofMicros (deadline - now)) with
      | Ok (Net.Received.Arrived bytes) =>
        if left ≤ bytes.length then () else Http.Serve.drain host socket deadline (left - bytes.length)
      | _ => ()

--| When a conversation must be over because the program has been asked to
--| stop, by `host.elapsed` in microseconds: `stopBy` if the stop was seen
--| before, two shares ([`Http.Serve.stopShare`]) from now if it is seen
--| now, and `None` if nobody has asked.
def Http.Serve.stopEnd (host: Http.Serve.Host r) (settings: Http.Serve.Settings) (stopBy: Option Nat):
    {Net | r} Option Nat :=
  match stopBy with
    | Some end => Some end
    | None => if Net.askedToStop () then Some ((host.elapsed ()).toMicros + 2 * Http.Serve.stopShare settings) else None

--| Writes a response that says the connection closes, then ends the
--| conversation in stages (RFC 9112 §9.6): no more will be sent
--| (`Net.finishSending`), and what the caller still sends is dropped
--| ([`Http.Serve.drain`]) within `settings.drainTime` and
--| `settings.drainBytes`. A caller who has gone, or won't take the bytes,
--| is nothing to act on: the connection is closed next either way.
--|
--| Once the program has been asked to stop ([`Http.Serve.stopEnd`] of
--| `stopBy`), the write has only until that end, if `settings.sendTime`
--| would be longer, and the drain stops there. Asked during the write, the
--| write itself ends in time for the stop ([`Net.send`]), and the drain
--| ends `settings.stopTime` after the write began, which is no later than
--| the stop's own limit. Either way a caller who didn't take the answer
--| isn't drained once the program is stopping: a failed `send` leaves
--| nothing to wait for.
def Http.Serve.write (host: Http.Serve.Host r) (settings: Http.Serve.Settings) (socket: Socket) (stopBy: Option Nat)
    (method: Http.Method) (response: Http.Response):
    {Net, Partial | r} () :=
  let dated := response.dated (host.now ())
  let end := Http.Serve.stopEnd host settings stopBy
  let now := (host.elapsed ()).toMicros
  let sendTime := match end with
    | Some end => Duration.ofMicros (Nat.min settings.sendTime.toMicros (end - now))
    | None => settings.sendTime
  let sent := Net.send (socket, [dated.toBytes (method := method) (close := True)], sendTime)
  Net.finishSending socket
  let over := match end with
    | Some end => Some end
    | None => if Net.askedToStop () then Some (now + settings.stopTime.toMicros) else None
  if over.isSome ∧ sent.isErr then ()
  else
    let drainEnd := (host.elapsed ()).toMicros + settings.drainTime.toMicros
    Http.Serve.drain host socket ((over.map (Nat.min drainEnd)).getOrElse drainEnd) settings.drainBytes

--| One request read from `socket` and answered, or given up on. `reader`
--| holds what has arrived; `deadline` is when, by `host.elapsed` in
--| microseconds, the whole request must have. Bytes after the first request are never looked at.
--|
--| `firstBy` is when its first byte must have: a connection silent till
--| then is closed with no answer, as any that never said anything is.
--|
--| A client that waits for a `100 Continue` before it sends the body
--| ([`Http.Reader.awaitsContinue`]) is sent one, once, as soon as the head
--| has been read and not refused; `continued` says that it has been. A head
--| that is refused, for the length it declares say, gets that answer alone.
--|
--| `stopBy` is set once the program has been seen to be asked to stop:
--| when the conversation must be over ([`Http.Serve.stopEnd`]), with
--| `deadline` already brought forward. The first time
--| [`Net.askedToStop`] says so, the deadline becomes
--| [`Http.Serve.stopShare`] from then, if that is sooner. Until then no
--| `receive` waits longer than that share, so a stop is seen while a
--| client is silent.
def Http.Serve.converse (host: Http.Serve.Host r) (settings: Http.Serve.Settings)
    (respond: Http.Request → {r} Http.Outcome) (socket: Socket) (firstBy deadline: Nat) (stopBy: Option Nat)
    (continued: Bool) (reader: Http.Reader):
    {Net, Partial | r} () :=
  let refuse: Option Nat → Http.Refusal → {Net, Partial | r} () := end refusal =>
    host.unread { status = refusal.status, reason = refusal.reason, asked = reader.asked }
    Http.Serve.write host settings socket end Http.Method.Get refusal.toResponse
  let late: Option Nat → {Net, Partial | r} () := end =>
    if reader.isIdle then () else refuse end (Http.Wire.no 408 "the request didn't arrive in time")
  -- `held` answers as `reader` would, and doesn't read again what has been read ([`Http.Reader.readingsAgree`]).
  let (reading, held) := reader.next
  match reading with
    | Complete request _ =>
      let outcome := respond request
      match outcome.failure.orElse outcome.refusal with
        | Some why =>
          -- The reason is the service's own words, which may quote the caller's.
          host.say "${outcome.response.status.code} ${Http.Serve.requestLine request}: ${why}".showingDirection
        | None => ()
      Http.Serve.write host settings socket stopBy request.method outcome.response
    | Refused refusal => refuse stopBy refusal
    | More =>
      let now := (host.elapsed ()).toMicros
      let share := Http.Serve.stopShare settings
      let end := Http.Serve.stopEnd host settings stopBy
      let due := if end.isSome ∧ stopBy.isNone then Nat.min deadline (now + share) else deadline
      -- Until the first byte the sooner limit is the one that counts.
      let waitTo := if reader.isIdle then Nat.min due firstBy else due
      if waitTo ≤ now then late end
      else
        let left := waitTo - now
        let wait := if end.isSome then left else Nat.min left share
        if held.awaitsContinue ∧ ¬continued then
          let sendTime := Duration.ofMicros (Nat.min settings.sendTime.toMicros left)
          match Net.send (socket, [Http.Wire.continue], sendTime) with
            | Ok _ => Http.Serve.converse host settings respond socket firstBy due end True held
            | Err _ => ()
        else
          match Net.receive (socket, Duration.ofMicros wait) with
            | Ok (Net.Received.Arrived bytes) =>
              Http.Serve.converse host settings respond socket firstBy due end continued (held.feed bytes)
            | Ok Net.Received.TimedOut =>
              -- A wait cut short to look for a stop isn't the request's time running out.
              if wait == left then late end
              else Http.Serve.converse host settings respond socket firstBy due end continued held
            | Ok Net.Received.Closed => ()
            | Err _ => ()

--| One connection, from accepted to closed: [`Http.Serve.converse`], and
--| then the socket is closed whichever way that ended.
def Http.Serve.connection (host: Http.Serve.Host r) (settings: Http.Serve.Settings)
    (respond: Http.Request → {r} Http.Outcome) (socket: Socket):
    {Net, Partial | r} () :=
  let now := (host.elapsed ()).toMicros
  let deadline := now + settings.requestTime.toMicros
  let firstBy := now + settings.firstByteTime.toMicros
  let _ := Fail.toResult (() =>
    Fail.closing (() => socket) Net.close (held =>
      Http.Serve.converse host settings respond held firstBy deadline None False
        (Http.Reader.start (limits := settings.limits))))
  ()

--| Connections, one after another, until the listener is told to stop.
--| `accept` failing for a reason that may pass (too many connections open,
--| or the system's own trouble) is tried again after `settings.retryPause`.
def Http.Serve.loop (host: Http.Serve.Host r) (settings: Http.Serve.Settings)
    (respond: Http.Request → {r} Http.Outcome) (listener: Listener):
    {Net, Fail, Partial | r} () :=
  match Net.accept listener with
    | Ok socket =>
      Http.Serve.connection host settings respond socket
      Http.Serve.loop host settings respond listener
    | Err Net.Error.Stopping =>
      Net.stopListening listener
      host.say "stopped"
    | Err Net.Error.Stale => Fail.fail "the listener was closed while the service was running"
    | Err _ =>
      host.pause settings.retryPause
      Http.Serve.loop host settings respond listener

--| The server over `Net`, with the clock and the printing given as
--| `host`: what [`Http.serve`] runs on the real ones and a test on
--| scripted ones. Fails at the start if it can't listen; otherwise says
--| `listening on 127.0.0.1:8080`, serves until told to stop, and says
--| `stopped`.
def Http.serveOver (host: Http.Serve.Host r) (reach: Net.Interface) (port: Nat)
    (settings: Http.Serve.Settings) (respond: Http.Request → {r} Http.Outcome):
    {Net, Fail, Partial | r} () :=
  match Net.listen (reach, port) with
    | Err error => Fail.fail "can't listen on port ${port}: ${Http.Serve.why error}"
    | Ok listening =>
      host.say "listening on ${Http.Serve.address reach}:${listening.port}"
      Http.Serve.loop host settings respond listening.listener

--| Serves `respond` on `port` until the program is stopped: the server of
--| [`Http.serve`], for a service written as a function from a request to
--| its response. Use it when the handlers perform an ability of the
--| program's own: the ability goes on `respond`'s arrow, and is handled
--| round the server. `respond` may perform `IO` itself as well, so a
--| handler can print.
--|
--| ```
--| def respond (request: Http.Request): {Throw Http.ApiError, Fail, Log} Http.Response :=
--|   Http.Routes.respond […] request
--|
--| def main(): {IO, Fail, Partial} () := Log.print (() => Http.serveWith respond)
--| ```
--|
--| For routes whose handlers only refuse and fail, [`Http.serve`] takes
--| the list itself. It listens on this machine only unless `reach` is
--| `Net.Interface.Everywhere`, which a container needs.
--|
--| It returns when the program is asked to stop (SIGTERM, SIGINT, SIGHUP
--| or SIGQUIT), once the request in hand is answered: it asks for a clean
--| stop ([`Net.stopCleanly`]) within `settings.stopTime`, and a request still
--| arriving then is given a quarter of that to finish before its 408. If a
--| handler is still running when `stopTime` is up, the line that says so
--| names its request by method and path ([`Http.Serve.requestLine`]), since
--| a function has no routes to name it by.
--|
--| `unread` is told of the requests that are refused before `respond` is
--| called ([`Http.serve`]). It may perform what `respond` may, so a service's log
--| can take them: `(unread := refused => Log.log refused.line)`.
@[shared.apart]
def Http.serveWith (port: Nat := 8080) (respond: Http.Request → {Throw Http.ApiError, Fail, IO | e} Http.Response)
    (reach: Net.Interface := Net.Interface.Loopback)
    (settings: Http.Serve.Settings := {}) (unread: Http.Unread → {Fail, IO | e} () := _ => ()):
    {IO, Fail, Partial | e} () :=
  Http.serveNaming Http.Serve.requestLine port respond reach settings (unread := unread)

--| `unread` with a failure of its own ignored: the caller is answered
--| whatever becomes of the note.
def Http.Serve.heard (unread: Http.Unread → {Fail | e} ()) (refused: Http.Unread): {e} () :=
  let _ := Fail.toResult (() => unread refused)
  ()

--| What a scripted run of a service left behind ([`Http.Test.scripted`]):
--| the lines the server said, how it ended (`Ok` once the callers ran
--| out), the callers it accepted and the peers it connected to, each with
--| what it was sent, and how long the run took on the test's clock. The
--| server gives each caller a second after its answer to hang up, so a
--| run takes a second for each caller besides what its waits cost.
type Http.Test.Served = {
  lines: List Text,
  ended: Result () Text,
  callers: List Net.Caller,
  called: List Net.Caller,
  elapsed: Duration
}

--| The first line of the answer each caller was sent: `HTTP/1.1 200 OK`.
--| For a caller that was first told `100 Continue` it is the line of the
--| answer after that, if one came.
def Http.Test.Served.statuses (served: Http.Test.Served): List Text := served.callers.map (caller =>
  let answer := (caller.heard.stripPrefix "HTTP/1.1 100 Continue\r\n\r\n").filter (!= "") |> .getOr caller.heard
  ((answer.splitOnce "\r\n").map .fst).getOr answer)

--| [`Http.serveWith`] for a test: the same loop, on the test's clock, its
--| lines kept instead of printed. It is run inside [`Http.Test.scripted`],
--| with the handlers `main` puts round `Http.serveWith` put round it.
--| Where the service's `unread` prints, a test's does `Emit.emit`, which
--| adds to the same lines. A `respond` that reads the clock reads the
--| test's.
def Http.Test.serve (respond: Http.Request → {Throw Http.ApiError, Fail, Clock | e} Http.Response)
    (settings: Http.Serve.Settings := {}) (unread: Http.Unread → {Emit Text, Fail | e} () := _ => ()):
    {Net, Clock, Emit Text, Fail, Partial | e} () :=
  Http.serveOver
    {
      now = () => Clock.now (),
      elapsed = () => Clock.elapsed (),
      pause = duration => Clock.pause duration,
      say = line => Emit.emit line,
      unread = Http.Serve.heard unread
    }
    Net.Interface.Loopback
    8080
    settings
    (request => Http.outcome respond request)

--| Runs a whole service on a scripted network and a clock that starts at
--| zero and moves only when the service waits ([`Net.scriptedTimed`]).
--| `peers` are met in order, one at each `accept` and each `connect`: a
--| caller of the service, then whatever the service calls for that
--| caller's request. `faults` are the network's ([`Net.Faults`]).
--|
--| ```
--| import Std (Fail, Http, Net, Throw)
--| import Std.Net.Step (Says)
--|
--| def respond (request: Http.Request): {Throw Http.ApiError, Fail} Http.Response :=
--|   Http.ok "hello"
--|
--| test "a caller is answered, and the server stops when the callers run out" :=
--|   let ran := Http.Test.scripted [[Says "GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8]] (() => Http.Test.serve respond)
--|   ran.statuses == ["HTTP/1.1 200 OK"] ∧ ran.ended == Ok ()
--| ```
--|
--| A service whose `main` is `Stock.overNet (() => Http.serveWith
--| respond)` is tested as `Http.Test.scripted peers (() => Stock.overNet
--| (() => Http.Test.serve respond))`.
def Http.Test.scripted (peers: List (List Net.Step))
    (faults: Net.Faults := Net.Faults.none) (service: () → {Net, Clock, Emit Text, Fail, Partial} ()):
    {Partial} Http.Test.Served :=
  let (((lines, ended), after), elapsed) := Clock.fixed (Instant.ofSeconds 0) (() =>
    let ran := Net.scriptedTimed faults peers (() => Emit.toListIn (() => Fail.toResult service))
    (ran, Clock.elapsed ()))
  { lines, ended, callers = after.filter (.connectedTo == None), called = after.filter (.connectedTo != None), elapsed }

--| What the host is told the program is in the middle of (host operation
--| `stop.doing`): `name`, with any character that changes the direction of
--| text written out ([`Text.showingDirection`]), as in the line for a 500.
--| The host prints it on one line, so a name's line ends are dropped there.
def Http.Serve.doing (name: Text): Host.Wire := Host.Wire.Words name.showingDirection

--| [`Http.serveWith`], with a name for each request in hand: what the
--| program says it was still answering if a handler runs past
--| `settings.stopTime` after a signal and the program is ended
--| (`asked to stop 8s ago, and still answering GET /zones/{id: Nat}: ended`,
--| on the error stream). `naming` gives words of the program's own, or the
--| client's only as [`Http.Serve.requestLine`] encodes them: a client's text
--| as it came could forge a line. A direction mark in the
--| name is written out all the same ([`Http.Serve.doing`]). The host keeps
--| the name while the handler runs. `unread` is [`Http.serve`]'s.
def Http.serveNaming (naming: Http.Request → Text) (port: Nat)
    (respond: Http.Request → {Throw Http.ApiError, Fail, IO | e} Http.Response) (reach: Net.Interface)
    (settings: Http.Serve.Settings) (unread: Http.Unread → {Fail, IO | e} () := _ => ()):
    {IO, Fail, Partial | e} () :=
  Net.stopCleanly settings.stopTime
  Net.listenOnly (() =>
    Http.serveOver
      {
        now = () => Clock.real (() => Clock.now ()),
        elapsed = () => Clock.real (() => Clock.elapsed ()),
        pause = duration => Clock.real (() => Clock.pause duration),
        say = line => IO.print line,
        unread = Http.Serve.heard unread
      }
      reach
      port
      settings
      (request =>
        let _ := IO.host ("stop.doing", Http.Serve.doing (naming request))
        let outcome := Http.outcome respond request
        let _ := IO.host ("stop.doing", Host.Wire.Absent)
        outcome))

--| Serves `routes` on `port` until the program is stopped:
--| `def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes`.
--| A list in which a route can never answer doesn't compile
--| ([`Http.Routes.hidden`]). It listens on this machine only unless
--| `reach` is `Net.Interface.Everywhere`, which a container needs.
--|
--| Whatever the routes' handlers perform besides refusing and failing
--| (`e`) is for the caller to handle, round the whole server, and can't
--| be `IO`, which the server performs itself (`E-DUPLICATE`). When they
--| print, or perform an ability of the program's own, write the service
--| as a function and serve it with [`Http.serveWith`], which this calls.
--|
--| The server's own network only listens ([`Net.listenOnly`]), so a service
--| isn't able to call another machine unless it says so. For one that does,
--| `main` puts [`Net.real`] round the server, and the connecting is done by
--| the handler of an ability, such as [`Http.Client.overNet`], between the
--| two, or by a route's handler itself, whose row then has `Net` in it.
--| Without `Net.real` in `main` neither compiles.
--|
--| It returns when the program is asked to stop (SIGTERM, SIGINT, SIGHUP
--| or SIGQUIT; a second one ends the program at once), once the request
--| in hand is answered ([`Http.serveWith`]).
--|
--| `unread` is told of the requests refused before any route is looked at,
--| for a log (this file's notes, "What the service never sees"). Unlike a
--| route's handler, it may print.
@[shared.apart]
def Http.serve (port: Nat := 8080) (routes: Http.Routes e)
    [auto reachable: Http.Routes.hidden routes = []]
    (reach: Net.Interface := Net.Interface.Loopback)
    (settings: Http.Serve.Settings := {}) (unread: Http.Unread → {Fail, IO | e} () := _ => ()):
    {IO, Fail, Partial | e} () :=
  Http.serveNaming
    (request => (Http.Routes.lineFor routes request).getOrElse "a request no route takes")
    port
    (Http.Routes.respondUnchecked routes)
    reach
    settings
    (unread := unread)

-- Tests, against scripted callers: no network.

--| A service with an answer, a refusal and a failure.
def Http.Tests.Serve.respond (request: Http.Request): {Throw Http.ApiError, Fail} Http.Response :=
  match request.path with
    | ["hello"] => Http.Response.ofJson Http.Status.ok (Json.JText "hi")
    | ["quoting", said] => Fail.fail "no such user ${said}"
    | ["broken", .._] => Fail.fail "the database is down"
    | ["busy"] => Throw.throw (Http.busy "tried 3 times")
    | _ => Http.refuse Http.Status.notFound "no_such_route" "nothing here"

--| `steps` with a silence of `gap` before each: a caller who is slow.
def Http.Tests.Serve.slowly (gap: Duration) (steps: List Net.Step): List Net.Step :=
  steps.flatMap (step => [Net.Step.Waits gap, step])

--| What a run of the server left behind: how it ended, the lines it
--| printed, the time on the scripted clock, and for each caller what it
--| was sent and whether it is still open.
type Http.Tests.Serve.Run = {
  ended: Result () Text,
  lines: List Text,
  millis: Nat,
  heard: List Text,
  open: List Bool,
  unsaid: List Nat
}

--| The server run against `callers` on a clock that moves only while the
--| loop waits ([`Net.scriptedTimed`] in [`Clock.fixed`]: a receive that
--| times out takes its whole limit, a caller's `Waits` its length, and a
--| pause its own), and with the faults asked for: `listen`
--| answering an error, the first `acceptFailures` calls of `accept`
--| answering `TooMany`, every `send` answering an error, and the service
--| asked to stop as caller `stopAfter` connects, or once the clock has run
--| for `stopAt`.
def Http.Tests.Serve.run (callers: List (List Net.Step)) (listen: Option Net.Error := None) (acceptFailures: Nat := 0)
    (send: Option Net.Error := None) (stopAfter: Option Nat := None) (stopAt: Option Duration := None):
    {Partial} Http.Tests.Serve.Run :=
  let faults: Net.Faults :=
    { listen, accept = List.replicate acceptFailures Net.Error.TooMany, send, stopAfter, stopAt }
  let (((lines, ended), after), millis) := Clock.fixed (Instant.ofSeconds 0) (() =>
    let ran := Net.scriptedTimed faults callers (() =>
      Emit.toListIn (() =>
        Fail.toResult (() =>
          Http.serveOver
            {
              now = () => Clock.now (),
              elapsed = () => Clock.elapsed (),
              pause = duration => Clock.pause duration,
              say = line => Emit.emit line
            }
            Net.Interface.Loopback
            8080
            {}
            (request => Http.outcome Http.Tests.Serve.respond request))))
    (ran, (Clock.elapsed ()).toMillis))
  {
    ended,
    lines,
    millis,
    heard = after.map (caller => (Bytes.concat caller.got).toTextLossy),
    open = after.map (.open),
    unsaid = after.map (.left.length)
  }

def Http.Tests.Serve.hello: Text := "GET /hello HTTP/1.1\r\nHost: a\r\n\r\n"

def Http.Tests.Serve.hi: Text :=
  "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ndate: Thu, 01 Jan 1970 00:00:00 GMT\r\ncontent-length: 4\r\nconnection: close\r\n\r\n\"hi\""

--| The first line of each answer.
def Http.Tests.Serve.statuses (run: Http.Tests.Serve.Run): List Text :=
  run.heard.map (heard => ((heard.splitOnce "\r\n").map (.fst)).getOr heard)

--| [`Http.serveWith`] of a responder that prints, where no socket can be
--| opened ([`IO.simulate`] answers every host operation `Absent`): what it
--| printed, and how the server ended.
def Http.Tests.Serve.withoutSockets(): {Partial} Pair (List Text) (Result () Text) :=
  let printing := (request: Http.Request) =>
    IO.print "asked for ${request.path.length} segment"
    Http.Tests.Serve.respond request
  IO.simulate [] (() => Fail.toResult (() => Http.serveWith printing))

--| The lines of a service whose responder performs an ability of its own
--| (`Emit Text`, a line for each request), over [`Http.serveWith`]'s loop
--| on scripted callers: the server's first line, the responder's, and
--| the server's last once the callers run out.
def Http.Tests.Serve.logged (callers: List (List Net.Step)): {Partial} List Text :=
  let logging := (request: Http.Request) =>
    Emit.emit "asked for ${request.path.length} segment"
    Http.Tests.Serve.respond request
  let ran := Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed Net.Faults.none callers (() =>
      Emit.toListIn (() =>
        Fail.toResult (() =>
          Http.serveOver
            {
              now = () => Clock.now (),
              elapsed = () => Clock.elapsed (),
              pause = duration => Clock.pause duration,
              say = line => Emit.emit line
            }
            Net.Interface.Loopback
            8080
            {}
            (request => Http.outcome logging request)))))
  ran.fst.fst

test "Http.Test.scripted: a service is run to its end, and its callers, lines and seconds are what is left" :=
  let ran :=
    Http.Test.scripted [[Net.Step.Says Http.Tests.Serve.hello.utf8], [Net.Step.Says Http.Tests.Serve.hello.utf8]] (() =>
      Http.Test.serve Http.Tests.Serve.respond)
  ran.statuses == ["HTTP/1.1 200 OK", "HTTP/1.1 200 OK"]
    ∧ (ran.callers.head.map .heard) == Some Http.Tests.Serve.hi
    ∧ ran.called == []
    ∧ ran.ended == Ok ()
    ∧ ran.lines.head == Some "listening on 127.0.0.1:8080"
    ∧ ran.elapsed == Duration.ofSeconds 2

test "Http.serveWith: a responder that prints is accepted; with no sockets the server fails at once, saying why" :=
  match Http.Tests.Serve.withoutSockets() with
    | MkPair printed ended =>
      printed == [] ∧ ended.mapError (why => why.startsWith "can't listen on port 8080") == Err True
test "Http.serveWith's loop: a responder's own ability is performed once for each request, in the caller's row" :=
  Http.Tests.Serve.logged [[Net.Step.Says Http.Tests.Serve.hello.utf8], [Net.Step.Says Http.Tests.Serve.hello.utf8]]
    == ["listening on 127.0.0.1:8080", "asked for 1 segment", "asked for 1 segment", "stopped"]
test "Http.serve: a request is answered, the connection closed, and one line printed" :=
  let run := Http.Tests.Serve.run [[Net.Step.Says Http.Tests.Serve.hello.utf8]]
  (run.ended, run.lines, run.heard, run.open)
    == (Ok (), ["listening on 127.0.0.1:8080", "stopped"], [Http.Tests.Serve.hi], [False])
test "Http.serve: asked to stop during the second request, it finishes that one and the third never starts" :=
  let slowly :=
    [Net.Step.Says "GET /hel".utf8, Net.Step.Says "lo HTTP/1.1\r\nHost: a\r\n".utf8, Net.Step.Says "\r\n".utf8]
  let run :=
    Http.Tests.Serve.run
      [[Net.Step.Says Http.Tests.Serve.hello.utf8], slowly, [Net.Step.Says Http.Tests.Serve.hello.utf8]]
      (stopAfter := Some 2)
  (run.ended, run.heard, run.open, run.unsaid, run.lines)
    == (
      Ok (),
      [Http.Tests.Serve.hi, Http.Tests.Serve.hi],
      [False, False],
      [0, 0],
      ["listening on 127.0.0.1:8080", "stopped"]
    )
test "Http.serve: asked to stop while a caller trickles after its answer, the drain still ends in its second" :=
  let chatter := Http.Tests.Serve.slowly (Duration.ofMillis 300) (List.replicate 50 (Net.Step.Says "x".utf8))
  let run :=
    Http.Tests.Serve.run
      [[Net.Step.Says Http.Tests.Serve.hello.utf8, ..chatter], [Net.Step.Says Http.Tests.Serve.hello.utf8]]
      (stopAfter := Some 1)
  (run.ended, run.heard, run.open, run.unsaid, run.millis) == (Ok (), [Http.Tests.Serve.hi], [False], [94], 1000)
test "Http.serve: two callers in turn, and a caller who sends in pieces" :=
  let run := Http.Tests.Serve.run [
    [Net.Step.Says Http.Tests.Serve.hello.utf8],
    [Net.Step.Says "GET /hel".utf8, Net.Step.Says "lo HTTP/1.1\r\nHost: a\r\n".utf8, Net.Step.Says "\r\n".utf8],
    [Net.Step.Says "GET /nowhere HTTP/1.1\r\nHost: a\r\n\r\n".utf8]
  ]
  (Http.Tests.Serve.statuses run, run.open, run.heard.take 2)
    == (
      ["HTTP/1.1 200 OK", "HTTP/1.1 200 OK", "HTTP/1.1 404 Not Found"],
      [False, False, False],
      [Http.Tests.Serve.hi, Http.Tests.Serve.hi]
    )
test "Http.serve: a refused request is answered with its refusal, and the next caller is served" :=
  let run := Http.Tests.Serve.run [
    [Net.Step.Says "GET /hello HTTP/1.1\r\nHost : a\r\n\r\n".utf8, Net.Step.Says Http.Tests.Serve.hello.utf8],
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (Http.Tests.Serve.statuses run, run.open, run.lines.length)
    == (["HTTP/1.1 400 Bad Request", "HTTP/1.1 200 OK"], [False, False], 2)
test "Http.serve: a caller who hangs up or is reset part-way is closed and sent nothing" :=
  let run := Http.Tests.Serve.run [
    [Net.Step.Says "GET /hel".utf8, Net.Step.HangsUp],
    [Net.Step.HangsUp],
    [Net.Step.Says "GET /hel".utf8, Net.Step.Resets],
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (run.ended, run.heard, run.open) == (Ok (), ["", "", "", Http.Tests.Serve.hi], [False, False, False, False])
test "Http.serve: silence part-way is a 408; silence from the start is closed with nothing" :=
  let run := Http.Tests.Serve.run [[Net.Step.Says "GET /hel".utf8], [], [Net.Step.Says Http.Tests.Serve.hello.utf8]]
  (Http.Tests.Serve.statuses run, run.open)
    == (["HTTP/1.1 408 Request Timeout", "", "HTTP/1.1 200 OK"], [False, False, False])
test "Http.serve: one byte at a time is answered if in time, and a 408 once the whole request's time is up" :=
  let trickle := Http.Tests.Serve.hello.utf8.toList.map (byte => Net.Step.Says (Bytes.fromList [byte]))
  let inTime := Http.Tests.Serve.run [trickle]
  let late := Http.Tests.Serve.run [
    Http.Tests.Serve.slowly (Duration.ofSeconds 2) trickle,
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (inTime.heard, inTime.open) == ([Http.Tests.Serve.hi], [False])
    ∧ (Http.Tests.Serve.statuses late, late.open, late.ended)
      == (["HTTP/1.1 408 Request Timeout", "HTTP/1.1 200 OK"], [False, False], Ok ())
test "Http.serve: a refusal of 500 or more is printed with its reason, and a caller's own isn't" :=
  let run :=
    Http.Tests.Serve.run
      (["/busy", "/nowhere"].map (path => [Net.Step.Says "GET ${path} HTTP/1.1\r\nHost: a\r\n\r\n".utf8]))
  Http.Tests.Serve.statuses run == ["HTTP/1.1 503 Service Unavailable", "HTTP/1.1 404 Not Found"]
    ∧ run.lines == ["listening on 127.0.0.1:8080", "503 GET /busy: busy: tried 3 times", "stopped"]
    ∧ !run.heard.any (.contains "tried")

test "Http.serve: a failing handler is a 500 without the reason, which is printed" :=
  let run := Http.Tests.Serve.run [
    [Net.Step.Says "GET /broken HTTP/1.1\r\nHost: a\r\n\r\n".utf8],
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (Http.Tests.Serve.statuses run, run.lines, run.heard.any (.contains "database"), run.open)
    == (
      ["HTTP/1.1 500 Internal Server Error", "HTTP/1.1 200 OK"],
      ["listening on 127.0.0.1:8080", "500 GET /broken: the database is down", "stopped"],
      False,
      [False, False]
    )
test "Http.Outcome.line: the status, the request without its query, the time, and why" :=
  let line := (respond: Http.Request → {Throw Http.ApiError, Fail} Http.Response) =>
    let request := (Http.Test.get "/users/a%20b?token=s3cret").withHeader "authorization" "Bearer s3cret"
    (Http.outcome respond request).line request (Duration.ofMicros 12900)
  [
    line (_ => Http.ok "hi"),
    line (_ => Http.refuse Http.Status.notFound "no_such_user" "no user s3cret"),
    line (_ => Throw.throw (Http.busy "tried 3 times")),
    line (_ => Fail.fail "the rate\u{202e} table is empty")
  ]
    == ["200 GET /users/a%20b in 12 ms", "404 GET /users/a%20b in 12 ms: no_such_user",
      "503 GET /users/a%20b in 12 ms: busy: tried 3 times",
      "500 GET /users/a%20b in 12 ms: the rate\\u{202e} table is empty"]
test "Http.serve: a direction mark in the name of the request in hand is written out for the host" :=
  (Http.Serve.doing "GET /users/ada\u{202e}nimda \u{200f}").asText == Some "GET /users/ada\\u{202e}nimda \\u{200f}"
    ∧ (Http.Serve.doing "GET /zones/{id: Nat}").asText == Some "GET /zones/{id: Nat}"
test "Http.serveWith names the request in hand by method and path: encoded, on one line, without the query" :=
  let named := (address: Text) =>
    match (Http.Reader.start.feed "GET ${address} HTTP/1.1\r\nHost: a\r\n\r\n".utf8).next.fst with
      | Complete request _ => Http.Serve.requestLine request
      | _ => "not read"
  named "/zones/3?token=abc" == "GET /zones/3"
    ∧ named "/a:%20ended/b%E2%80%AE" == "GET /a:%20ended/b%E2%80%AE"
    ∧ Http.Serve.requestLine { Http.Test.get "/a" | path = ["a\nb"] } == "GET /a%0Ab"
test "Http.serve: a direction mark from the caller is written out in the printed reason" :=
  (Http.Tests.Serve.run [[Net.Step.Says "GET /quoting/ada%E2%80%AEnimda HTTP/1.1\r\nHost: a\r\n\r\n".utf8]]).lines
    == ["listening on 127.0.0.1:8080", "500 GET /quoting/ada%E2%80%AEnimda: no such user ada\\u{202e}nimda", "stopped"]
test "Http.serve: a second request in the same bytes isn't answered" :=
  let run := Http.Tests.Serve.run [[Net.Step.Says (Http.Tests.Serve.hello ++ Http.Tests.Serve.hello).utf8]]
  (run.heard, run.open) == ([Http.Tests.Serve.hi], [False])
test "Http.serve: HEAD gets the length and no body" :=
  (Http.Tests.Serve.run [[Net.Step.Says "HEAD /hello HTTP/1.1\r\nHost: a\r\n\r\n".utf8]]).heard
    == ["HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ndate: Thu, 01 Jan 1970 00:00:00 GMT\r\ncontent-length: 4\r\nconnection: close\r\n\r\n"]
test "Http.serve: a caller reset or too slow while written to is closed, and the loop goes on" :=
  [Net.Error.PeerGone, Net.Error.TooSlow].all (error =>
    let run :=
      Http.Tests.Serve.run
        [
          [Net.Step.Says Http.Tests.Serve.hello.utf8],
          [Net.Step.Says "GET /hel".utf8],
          [Net.Step.Says Http.Tests.Serve.hello.utf8]
        ]
        (send := Some error)
    (run.ended, run.heard, run.open) == (Ok (), ["", "", ""], [False, False, False]))
test "Http.serve: accept failing for a passing reason is tried again after a pause" :=
  let run := Http.Tests.Serve.run [[Net.Step.Says Http.Tests.Serve.hello.utf8]] (acceptFailures := 3)
  -- Three pauses of 100 ms, then the second the drain waits for the caller's end.
  (run.ended, run.heard, run.open, run.millis) == (Ok (), [Http.Tests.Serve.hi], [False], 1300)
test "Http.serve: a port that can't be listened on is a failure at the start, with nothing printed" :=
  let run := Http.Tests.Serve.run [[Net.Step.Says Http.Tests.Serve.hello.utf8]] (listen := Some Net.Error.PortInUse)
  (run.ended, run.lines, run.heard) == (Err "can't listen on port 8080: another program has the port", [], [])
test "Http.serve: the path in a 500's line is percent-encoded, so it can't look like a second line" :=
  (Http.Tests.Serve.run [
    [Net.Step.Says "GET /broken/a:%20down%20500%20GET%20/admin/caf%C3%A9 HTTP/1.1\r\nHost: a\r\n\r\n".utf8]
  ]).lines
    == ["listening on 127.0.0.1:8080", "500 GET /broken/a:%20down%20500%20GET%20/admin/caf%C3%A9: the database is down",
      "stopped"]
test "Http.serve: after a refusal, the body still arriving is read and dropped before the close" :=
  let run := Http.Tests.Serve.run [
    [
      Net.Step.Says "POST /hello HTTP/1.1\r\nHost: a\r\nContent-Length: 9999999\r\n\r\naaaa".utf8,
      Net.Step.Says "bbbb".utf8,
      Net.Step.Says "cccc".utf8,
      Net.Step.HangsUp
    ],
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (Http.Tests.Serve.statuses run, run.unsaid, run.open)
    == (["HTTP/1.1 413 Content Too Large", "HTTP/1.1 200 OK"], [1, 0], [False, False])
test "Http.serve: a caller who asks first is told to go on, once, and then answered" :=
  let head := "POST /hello HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 6\r\n\r\n"
  let go := "HTTP/1.1 100 Continue\r\n\r\n"
  let run := Http.Tests.Serve.run [
    [Net.Step.Says head.utf8, Net.Step.Says "abcdef".utf8],
    [
      Net.Step.Says head.utf8,
      ..Http.Tests.Serve.slowly (Duration.ofSeconds 4) (["abc", "def"].map (piece => Net.Step.Says piece.utf8))
    ],
    -- It didn't wait: with some of the body there, or all, nothing is said first.
    [Net.Step.Says (head ++ "abc").utf8, Net.Step.Says "def".utf8],
    [Net.Step.Says (head ++ "abcdef").utf8],
    [Net.Step.Says (head.replace "HTTP/1.1" "HTTP/1.0").utf8, Net.Step.Says "abcdef".utf8]
  ]
  (run.ended, run.heard)
    == (
      Ok (),
      [
        go ++ Http.Tests.Serve.hi,
        go ++ Http.Tests.Serve.hi,
        Http.Tests.Serve.hi,
        Http.Tests.Serve.hi,
        Http.Tests.Serve.hi
      ]
    )
test "Http.serve: a caller who asks first and is refused by the head alone isn't told to go on" :=
  let asking := (rest: Text) =>
    [Net.Step.Says "POST /hello HTTP/1.1\r\nHost: a\r\n${rest}\r\n\r\n".utf8, Net.Step.HangsUp]
  let run := Http.Tests.Serve.run [
    asking "Expect: 100-continue\r\nContent-Length: 9999999",
    asking "Expect: 100-continue\r\nContent-Length: x",
    asking "Expect: something-else\r\nContent-Length: 3",
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  Http.Tests.Serve.statuses run
    == ["HTTP/1.1 413 Content Too Large", "HTTP/1.1 400 Bad Request", "HTTP/1.1 417 Expectation Failed",
      "HTTP/1.1 200 OK"]
test "Http.serve: unread is told of each request that respond never saw, with what it asked for and never its query, and no other" :=
  let says := (text: Text) => Net.Step.Says text.utf8
  let calls: List (List Net.Step) := [
    [says "POST /a/b%20c?token=s3cret HTTP/1.1\r\nHost: a\r\nContent-Length: 9999999\r\n\r\n"],
    [says "\r\nPUT http://a/a?token=s3cret HTTP/1.1\r\nHost: a\r\nExpect: s3cret\r\n\r\n"],
    [says "GET /a HTTP/2.0\r\n\r\n"],
    [says "GET /a HTTP/1.1\r\nHost : a\r\n\r\n"],
    -- A chunk that is too large, and a body that doesn't arrive, after the head was read.
    [says "PATCH /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n", says "ffffff\r\n"],
    [says "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\n"],
    [says "GET /a HTTP/1.1\r\nHost:"],
    -- No first line that can be read.
    [says "s3cret\r\n\r\n"],
    [says "GET /%zz-s3cret HTTP/1.1\r\nHost: a\r\n\r\n"],
    [says "GET /s3cret"],
    [says Http.Tests.Serve.hello],
    [says "GET /nowhere HTTP/1.1\r\nHost: a\r\n\r\n"],
    [],
    [says "GET /hel", Net.Step.HangsUp]
  ]
  let noting := Http.Test.scripted calls (() =>
    Http.Test.serve Http.Tests.Serve.respond (unread := refused => Emit.emit refused.line))
  let failing := Http.Test.scripted calls (() =>
    Http.Test.serve Http.Tests.Serve.respond (unread := refused => Fail.fail refused.reason))
  let quiet := Http.Test.scripted calls (() => Http.Test.serve Http.Tests.Serve.respond)
  noting.lines
    == ["listening on 127.0.0.1:8080", "413 POST /a/b%20c: the body is over 1048576 bytes",
      "417 PUT /a: the only Expect met is 100-continue", "505 GET /a: only HTTP/1.1 and HTTP/1.0 are read",
      "400 GET /a: a header's name is followed at once by a colon", "413 PATCH /a: the body is over the limit",
      "408 POST /a: the request didn't arrive in time", "408 GET /a: the request didn't arrive in time",
      "400: the request line is a method, a target and a version, one space between",
      "400: the target has a bad escape, a control or line-breaking character, or bytes that aren't UTF-8",
      "408: the request didn't arrive in time", "stopped"]
    ∧ quiet.lines == ["listening on 127.0.0.1:8080", "stopped"]
    ∧ (failing.lines, failing.ended) == (quiet.lines, Ok ())
    ∧ [noting.statuses, failing.statuses] == [quiet.statuses, quiet.statuses]
test "Http.Test.Served.statuses: the answer's, after a 100 Continue too" :=
  let ran :=
    Http.Test.scripted
      [
        [
          Net.Step.Says "POST /hello HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 6\r\n\r\n".utf8,
          Net.Step.Says "abcdef".utf8
        ],
        [Net.Step.Says Http.Tests.Serve.hello.utf8]
      ]
      (() => Http.Test.serve Http.Tests.Serve.respond)
  ran.callers.map (.heard.startsWith "HTTP/1.1 100 Continue\r\n") == [True, False]
    ∧ ran.statuses == ["HTTP/1.1 200 OK", "HTTP/1.1 200 OK"]
test "Http.serve: told to go on, a caller who sends nothing gets a 408, and one that can't be told is closed" :=
  let asks :=
    [Net.Step.Says "POST /hello HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 6\r\n\r\n".utf8]
  let silent := Http.Tests.Serve.run [asks]
  let gone := Http.Tests.Serve.run [asks, [Net.Step.Says Http.Tests.Serve.hello.utf8]] (send := Some Net.Error.PeerGone)
  (silent.heard.map (.startsWith "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 408 "), silent.millis) == ([True], 31000)
    ∧ (gone.ended, gone.open) == (Ok (), [False, False])
test "Http.serve: a caller who goes on sending slowly after the answer is left after a second" :=
  let chatter := Http.Tests.Serve.slowly (Duration.ofMillis 300) (List.replicate 50 (Net.Step.Says "x".utf8))
  let run := Http.Tests.Serve.run [
    [Net.Step.Says Http.Tests.Serve.hello.utf8, ..chatter],
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (run.heard, run.open, run.unsaid, run.millis)
    == ([Http.Tests.Serve.hi, Http.Tests.Serve.hi], [False, False], [94, 0], 2000)
test "Http.serve: a caller who sends for ever after the answer is left at the byte limit" :=
  let flood := List.replicate 100 (Net.Step.Says (Text.repeat "x" 4096).utf8)
  let run := Http.Tests.Serve.run [
    [Net.Step.Says Http.Tests.Serve.hello.utf8, ..flood],
    [Net.Step.Says Http.Tests.Serve.hello.utf8]
  ]
  (run.heard, run.open, run.unsaid) == ([Http.Tests.Serve.hi, Http.Tests.Serve.hi], [False, False], [36, 0])
test "Http.serve: asked to stop while a request trickles in without end, it answers 408 a quarter of the stop time on and ends" :=
  let trickle := Http.Tests.Serve.slowly (Duration.ofMillis 100) (List.replicate 400 (Net.Step.Says "n".utf8))
  let run :=
    Http.Tests.Serve.run
      [[Net.Step.Says "GET /zo".utf8, ..trickle], [Net.Step.Says Http.Tests.Serve.hello.utf8]]
      (stopAfter := Some 1)
  (run.ended, Http.Tests.Serve.statuses run, run.open, run.millis)
    == (Ok (), ["HTTP/1.1 408 Request Timeout"], [False], 3000)
test "Http.serve: asked to stop, a caller silent part-way gets its 408 in 2 seconds, not 30, and one who sent nothing is closed" :=
  let unasked := Http.Tests.Serve.run [[Net.Step.Says "GET /hel".utf8]]
  let partWay := Http.Tests.Serve.run [[Net.Step.Says "GET /hel".utf8]] (stopAfter := Some 1)
  let nothing := Http.Tests.Serve.run [[]] (stopAfter := Some 1)
  (Http.Tests.Serve.statuses unasked, unasked.millis) == (["HTTP/1.1 408 Request Timeout"], 31000)
    ∧ (partWay.ended, Http.Tests.Serve.statuses partWay, partWay.millis)
      == (Ok (), ["HTTP/1.1 408 Request Timeout"], 3000)
    ∧ (nothing.ended, nothing.heard, nothing.open, nothing.millis) == (Ok (), [""], [False], 2000)
test "Http.serve: a HEAD of a Get route has its status, its headers and its body's length, and no body" :=
  let over := (request: Text) =>
    (Http.Test.overBytes Http.Tests.heads.answer
      "${request} HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n".utf8).toTextLossy
  -- The handler names the method it saw, so the two bodies differ by a letter.
  let head := (length: Text) =>
    "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncache-control: no-store\r\ncontent-length: ${length}\r\nconnection: close\r\n\r\n"
  over "HEAD /parcels/7" == head "18" ∧ over "GET /parcels/7" == head "17" ++ "\"parcel 7 by GET\""
test "Http.serve: asked to stop in the middle of a request, it sees it within a quarter of the stop time and gives a quarter more" :=
  -- Asked at 2.5 s, seen when the wait begun at 2 s ends at 4 s, late at 6 s; the drain then has its second.
  let run := Http.Tests.Serve.run [[Net.Step.Says "GET /hel".utf8]] (stopAt := Some (Duration.ofMillis 2500))
  (run.ended, Http.Tests.Serve.statuses run, run.millis, run.lines)
    == (Ok (), ["HTTP/1.1 408 Request Timeout"], 7000, ["listening on 127.0.0.1:8080", "stopped"])
test "Http.serve: asked to stop when the request's own limit is sooner, that limit stands" :=
  let run := Http.Tests.Serve.run [[Net.Step.Says "GET /hel".utf8]] (stopAt := Some (Duration.ofMillis 28500))
  (Http.Tests.Serve.statuses run, run.millis) == (["HTTP/1.1 408 Request Timeout"], 31000)
test "Http.serve: once stopping, a caller who won't take the answer has what is left of half the stop time, not the send limit" :=
  let unasked := Http.Tests.Serve.run [[Net.Step.Says Http.Tests.Serve.hello.utf8]] (send := Some Net.Error.TooSlow)
  let asked :=
    Http.Tests.Serve.run
      [[Net.Step.Says Http.Tests.Serve.hello.utf8]]
      (send := Some Net.Error.TooSlow)
      (stopAfter := Some 1)
  -- Unasked: the send's 10 s and the drain's second. Asked: 4 s for both.
  (unasked.ended, unasked.millis) == (Ok (), 11000) ∧ (asked.ended, asked.open, asked.millis) == (Ok (), [False], 4000)
test "Http.serve: asked to stop while a caller won't take the answer, it isn't drained once the send has failed" :=
  -- The scripted send takes its whole 10 s; unasked, the drain's second follows it.
  let run :=
    Http.Tests.Serve.run
      [[Net.Step.Says Http.Tests.Serve.hello.utf8]]
      (send := Some Net.Error.TooSlow)
      (stopAt := Some (Duration.ofSeconds 3))
  (run.ended, run.open, run.millis, run.lines) == (Ok (), [False], 10000, ["listening on 127.0.0.1:8080", "stopped"])
test "Http.serve: a caller who says nothing is closed after 5 seconds with no answer; one who has begun keeps the 30" :=
  let silent := Http.Tests.Serve.run [[], [Net.Step.Says Http.Tests.Serve.hello.utf8]]
  let begun := Http.Tests.Serve.run [[Net.Step.Says "G".utf8]]
  let justInTime :=
    Http.Tests.Serve.run [[Net.Step.Waits (Duration.ofMillis 4900), Net.Step.Says Http.Tests.Serve.hello.utf8]]
  -- The second caller's drain is the last second.
  (silent.heard, silent.open, silent.millis) == (["", Http.Tests.Serve.hi], [False, False], 6000)
    ∧ (Http.Tests.Serve.statuses begun, begun.millis) == (["HTTP/1.1 408 Request Timeout"], 31000)
    ∧ (justInTime.heard, justInTime.millis) == ([Http.Tests.Serve.hi], 5900)
test "Http.serve: every response is dated, a refusal and a 500 too" :=
  let dates :=
    (Http.Tests.Serve.run [
      [Net.Step.Says Http.Tests.Serve.hello.utf8],
      [Net.Step.Says "GET /nowhere HTTP/1.1\r\nHost: a\r\n\r\n".utf8],
      [Net.Step.Says "nonsense\r\n\r\n".utf8],
      [Net.Step.Says "GET /broken HTTP/1.1\r\nHost: a\r\n\r\n".utf8]
    ]).heard.map
      (heard => (heard.splitOn "\r\n").filter (.startsWith "date: "))
  dates == List.replicate 4 ["date: Thu, 01 Jan 1970 00:00:00 GMT"]

test "Http.Test.serve: a service that reads the clock reads the test's" :=
  let respond := (_: Http.Request) =>
    Clock.pause (Duration.ofSeconds 3)
    Http.ok "${(Clock.elapsed ()).toMillis}"
  let ran := Http.Test.scripted [[Net.Step.Says Http.Tests.Serve.hello.utf8]] (() => Http.Test.serve respond)
  ran.callers.map (.heard.endsWith "\"3000\"") == [True] ∧ ran.elapsed == Duration.ofSeconds 4
