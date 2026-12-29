--| `Net`: listening for connections, making them, and talking over them, as
--| an ability. A serving loop or a client says `{Net}` in its row; `main`
--| puts the real network on with [`Net.real`], and a test puts on callers it
--| scripts, [`Net.scripted`], so the loop is tested with no socket and no
--| waiting. A test of a client, whose other end must hear before it
--| answers, uses [`Net.expecting`] or [`Net.answering`].
--|
--|   import Std (Duration, Net, Socket)
--|
--|   def echo (socket: Socket): (turns: Nat) → {Net} ()
--|     | 0 => Net.close socket
--|     | Succ turns =>
--|       match Net.receive (socket, Duration.ofSeconds 5) with
--|         | Ok (Net.Received.Arrived bytes) =>
--|           match Net.send (socket, [bytes], Duration.ofSeconds 5) with
--|             | Ok _ => echo socket turns
--|             | Err _ => Net.close socket
--|         | _ => Net.close socket
--|
--| **Waiting.** `accept` waits for a caller for as long as it takes.
--| `receive` and `send` each take a time limit, at most a day, so one caller
--| who goes quiet, or stops reading, can't hold a server that serves one at
--| a time. A limit of zero doesn't wait: it is not "no limit". `receive`
--| answers with what has arrived, at most 64 KiB, and never waits for a
--| whole message: a reader puts the pieces together. The limits are each
--| call's own; a limit on a whole request is the difference of two
--| `Clock.elapsed` readings, and [`Net.scriptedTimed`] tests a loop that
--| keeps one.
--|
--| **Hearing while sending.** `send` doesn't look at what arrives. When the
--| other side may answer before it has taken everything (a server that
--| refuses a long request from its start, or that answers as it reads), send
--| with `sendWatching`: where `send` would wait for room, it also stops once
--| there is something to receive, and says how many bytes went.
--|
--|   match Net.sendWatching (socket, [request], limit) with
--|     | Ok Net.Sent.Whole => … -- all of it went: receive the answer
--|     | Ok (Net.Sent.Part taken) => … -- receive, then go on from `request.drop taken`, or don't
--|     | Err error => …
--|
--| **Connecting.** `connect` takes where to and one time limit for all of
--| it, finding the name included:
--|
--|   match Net.connect ({ host = "db.internal", port = 5432 }, Duration.ofSeconds 5) with
--|     | Ok socket => …
--|     | Err Net.Error.NoSuchName => …
--|     | Err Net.Error.Refused => …
--|     | Err Net.Error.TimedOut => …
--|     | Err other => …
--|
--| The host is a name, which the system looks up as it does for every
--| program on the machine (its hosts file, then its resolver), or an
--| address, `127.0.0.1` or `::1`, which isn't looked up. The system's lookup
--| also reads the old short forms of an IPv4 address as addresses, not
--| names: `127.1` and `2130706433` are both 127.0.0.1. A name with several
--| addresses has each tried in the system's order, one at a time, until one
--| connects: each is given the time that is left divided by the addresses
--| that are left, and at least two seconds while that much is left, so one
--| that never answers can't use up the others' time. If none connects the
--| answer is why the first failed, `TimedOut` if it used up its share. A
--| port over 65535 is `Other`, and then a limit of zero is `TimedOut`, at
--| once and with no lookup. The socket is as one from `accept`. A name is
--| looked up at each `connect`: nothing is remembered.
--|
--| [`Net.listenOnly`] is [`Net.real`] without `connect`, for a program that
--| only answers: [`Http.serve`] runs on it, so `stitchwort audit` doesn't
--| say that every service can call out.
--|
--| **Addresses.** Listening is IPv4 only: `Loopback` is 127.0.0.1 and
--| `Everywhere` is 0.0.0.0, so a caller who uses an IPv6 address (`::1`)
--| isn't heard. `connect` reaches either kind.
--|
--| **Handles.** A [`Listener`] and a [`Socket`] are made only by `listen`,
--| `accept` and `connect`. One that is closed, or was never open, is
--| `Stale` in every operation and never reaches another connection.
--| Whatever a program leaves open is closed when it ends. A `connect` that
--| fails, or runs out of time, leaves nothing open.
--|
--| **Limits.** A program may hold 1,024 listeners and sockets open at once;
--| the next `listen`, `accept` or `connect` answers `TooMany` until one is
--| closed. One `receive` gives at most 64 KiB (65,536 bytes). A time limit
--| longer than a day is a day. At most 32 lookups of names may be under way
--| at once, those a `connect` gave up waiting for included, since the
--| system's lookup can't be stopped; the next `connect` by name answers
--| `TooMany` until one ends.
--|
--| **Runners.** `stitchwort run`, `--native` and a built executable have
--| sockets, on Unix. `--js` refuses a program that reaches [`Net.real`] or
--| [`Net.listenOnly`] before it runs (`E-JS-HOST`, which lists the socket
--| operations the program reaches). In the playground it stops at its
--| first one, with "this runner can't perform `net.listen`" (or
--| `net.connect`).
-- docs/proposals/net.md. The host side is crates/rt/src/host/net.rs.

--| An open connection: what `accept` and `connect` give, and `receive`,
--| `send` and `close` take.
-- The host's number for it under `Net.real`; the caller's place in the
-- script under `Net.scripted`.
abstract type Socket = { number: Nat }

--| A port being listened on: what `listen` gives, and `accept` and
--| `stopListening` take.
abstract type Listener = { number: Nat }

--| The socket a handler of `Net` knows by `number`. For writing a handler,
--| as [`Net.real`] and [`Net.scripted`] are; a program gets its sockets from
--| `Net.accept`, and one made here is `Stale` unless the handler made it.
def Socket.fromNumber (number: Nat): Socket := { number = number }

--| The number a handler of `Net` knows the socket by. For writing a
--| handler; it means nothing to a program.
def Socket.toNumber (socket: Socket): Nat := socket.number

--| The listener a handler of `Net` knows by `number`. For writing a
--| handler; a program gets its listeners from `Net.listen`.
def Listener.fromNumber (number: Nat): Listener := { number = number }

--| The number a handler of `Net` knows the listener by. For writing a
--| handler; it means nothing to a program.
def Listener.toNumber (listener: Listener): Nat := listener.number

--| A socket made from a number has that number: what a proof about a
--| handler, such as [`Net.scripted`], goes on.
theorem Socket.toNumberFromNumber ∀ (number: Nat): (Socket.fromNumber number).toNumber = number := byComputing

--| Sockets with the same number are the same socket.
theorem Socket.ext ∀ (x y: Socket) (e: x.toNumber = y.toNumber): x = y := match x, y with
  | { number = _ }, { number = _ } => Eq.cong Socket.fromNumber e

--| `==` on sockets: whether they are the same connection, not whether two
--| connections go to the same place. It asks nothing of the network, so a
--| socket is still equal to itself once closed. It never equals one opened
--| later: neither [`Net.real`] nor a scripted network uses a number twice.
--| It says nothing about sockets of two networks, a scripted one and the
--| real one say: each numbers its own.
instance Socket.instDecEq: DecEq Socket := DecEq.byKey Socket.toNumber Socket.ext

--| A listener made from a number has that number.
theorem Listener.toNumberFromNumber ∀ (number: Nat): (Listener.fromNumber number).toNumber = number := byComputing

--| Which of the machine's addresses to listen on. There is no default:
--| the safe choice at a desk can't be reached in a container.
type Net.Interface =
  | Loopback -- 127.0.0.1: only programs on this machine can call
  | Everywhere -- 0.0.0.0: every address the machine has

--| What `listen` gives: the listener, and the port it is on, which is the
--| one asked for unless that was 0.
type Net.Listening = { listener: Listener, port: Nat }

--| Where `connect` connects to: a machine, by its name (`"db.internal"`) or
--| its address (`"127.0.0.1"`, `"::1"`), and a port there.
type Net.Address = { host: Text, port: Nat }

--| What a `receive` found.
type Net.Received =
  | Arrived (bytes: Bytes) -- what has come so far: at least one byte, at most 64 KiB
  | Closed -- the caller hung up, in order; nothing more will come
  | TimedOut -- nothing came in the time allowed

--| How much a `sendWatching` sent.
type Net.Sent =
  | Whole -- every byte
  | Part (taken: Nat) -- this many of the bytes, from the first, and then there was something to receive: bytes, or that the other side hung up

--| Why an operation of `Net` failed.
type Net.Error =
  | PortInUse -- `listen`: the port is taken; on macOS a listener on `Loopback` and another on `Everywhere` can share a port, and the one on `Loopback` gets this machine's callers
  | NotAllowed -- `listen`: the port needs a right the program lacks (under 1024, usually)
  | Stopping -- `accept`: the program has been asked to stop; under `Net.scripted`, no caller is left
  | PeerGone -- `receive`, `send`, `sendWatching`: the connection was reset, or written to after the caller left
  | TooSlow -- `send`, `sendWatching`: the caller didn't take the bytes in time; some may have gone
  | Stale -- the handle is closed, was never open, or is the other kind
  | TooMany -- `listen`, `accept`, `connect`: 1,024 handles are open, or the system refused another; `connect`: 32 lookups of names are still under way
  | NoSuchName -- `connect`: the system found no address for the name, or couldn't ask
  | Refused -- `connect`: the machine answered that nothing listens on that port; under `Net.scripted`, no peer is left
  | TimedOut -- `connect`: no connection was made in the time allowed, the lookup of the name included
  | Other (why: Text) -- anything else, in the system's words, for a log

--| Listening for callers and talking to them.
ability Net where
  listen: (Net.Interface, Nat) → {Net} Result Net.Listening Net.Error -- starts listening on a port; port 0 lets the system pick, and the answer says which
  accept: Listener → {Net} Result Socket Net.Error -- waits for the next caller
  receive: (Socket, Duration) → {Net} Result Net.Received Net.Error -- what has arrived, waiting at most that long for the first of it, and not at all for a limit of zero; after an error the socket is only good for `close`
  send: (Socket, List Bytes, Duration) → {Net} Result () Net.Error -- sends every piece, in order, within that long, and once the program is asked to stop no later than [`Net.stopCleanly`] allows; after an error nothing more can be sent, and the socket is good for `receive`, of what had arrived, and for `close`
  sendWatching: (Socket, List Bytes, Duration) → {Net} Result Net.Sent Net.Error -- `send`, but where it has to wait for the other side to take more it stops as soon as there is something to receive; what goes without a wait goes whole, whatever has arrived. After a `Part`, receive before trying again, and after a `Closed` use `send`: a hang-up is there to be received for ever
  finishSending: Socket → {Net} () -- says we will send no more, so the caller sees the end of the answer, while it can still be received from; a `send` afterwards is `PeerGone`; on a stale socket, or a second time, nothing
  close: Socket → {Net} () -- hangs up, at once; on a socket already closed, nothing
  askedToStop: () → {Net} Bool -- whether the program has been asked to stop ([`Net.stopCleanly`]): what `accept` says with `Stopping`, for a program in the middle of a conversation; it doesn't wait
  stopListening: Listener → {Net} () -- gives the port back; on a listener already stopped, nothing
  connect: (Net.Address, Duration) → {Net} Result Socket Net.Error -- connects to a port of a machine, by name or address, within that long in all, and once the program is asked to stop no later than [`Net.stopCleanly`] allows; a failure leaves nothing open

-- The real network

--| The error in a host operation's answer: `Items [Words code, Words why]`,
--| where `code` is one of [`Net.Error`]'s names. Any other answer is
--| `Other`, so a wrong answer can't become a wrong value.
def Net.errorOf: (answer: Host.Wire) → Net.Error
  | Host.Wire.Items [Host.Wire.Words code, Host.Wire.Words why] =>
    if code == "PortInUse" then Net.Error.PortInUse
    else if code == "NotAllowed" then Net.Error.NotAllowed
    else if code == "Stopping" then Net.Error.Stopping
    else if code == "PeerGone" then Net.Error.PeerGone
    else if code == "TooSlow" then Net.Error.TooSlow
    else if code == "Stale" then Net.Error.Stale
    else if code == "TooMany" then Net.Error.TooMany
    else if code == "NoSuchName" then Net.Error.NoSuchName
    else if code == "Refused" then Net.Error.Refused
    else if code == "TimedOut" then Net.Error.TimedOut
    else Net.Error.Other why
  | _ => Net.Error.Other "the host gave an answer `Net` doesn't know"

--| A number for the host.
def Net.number (n: Nat): Host.Wire := Host.Wire.Number (OfNat n)

--| A time limit for the host, in whole milliseconds, rounded up: a limit
--| that isn't zero never becomes one that is.
def Net.limit (limit: Duration): Host.Wire := Net.number ((limit.toMicros + 999) / 1000)

--| `net.listen`'s answer, `Items [Number handle, Number port]`.
def Net.listened: (answer: Host.Wire) → Result Net.Listening Net.Error
  | Host.Wire.Items [Host.Wire.Number (OfNat number), Host.Wire.Number (OfNat port)] =>
    Ok { listener = Listener.fromNumber number, port = port }
  | answer => Err (Net.errorOf answer)

--| `net.accept`'s answer, and `net.connect`'s: `Number handle`.
def Net.accepted: (answer: Host.Wire) → Result Socket Net.Error
  | Host.Wire.Number (OfNat number) => Ok (Socket.fromNumber number)
  | answer => Err (Net.errorOf answer)

--| `net.receive`'s answer: `Bytes`, or `Number 0` for closed and `Number 1`
--| for timed out.
def Net.received: (answer: Host.Wire) → Result Net.Received Net.Error
  | Host.Wire.Bytes bytes => Ok (Net.Received.Arrived bytes)
  | Host.Wire.Number (OfNat which) =>
    if which == 0 then Ok Net.Received.Closed
    else if which == 1 then Ok Net.Received.TimedOut
    else Err (Net.Error.Other "the host gave an answer `Net` doesn't know")
  | answer => Err (Net.errorOf answer)

--| `net.send`'s answer, `Number 0`: not `Absent`, which a host that does
--| nothing answers ([`IO.simulate`]), and that is no send.
def Net.sent: (answer: Host.Wire) → Result () Net.Error
  | Host.Wire.Number (OfNat which) =>
    if which == 0 then Ok () else Err (Net.Error.Other "the host gave an answer `Net` doesn't know")
  | answer => Err (Net.errorOf answer)

--| `net.sendWatching`'s answer to a send of `length` bytes: `Number taken`,
--| how many went.
def Net.sentWatching (length: Nat): (answer: Host.Wire) → Result Net.Sent Net.Error
  | Host.Wire.Number (OfNat taken) =>
    if taken == length then Ok Net.Sent.Whole
    else if taken < length then Ok (Net.Sent.Part taken)
    else Err (Net.Error.Other "the host gave an answer `Net` doesn't know")
  | answer => Err (Net.errorOf answer)

--| A `connect` on the machine's network: [`Net.real`]'s.
def Net.connectOnHost (ask: (Net.Address, Duration)): {IO | e} Result Socket Net.Error :=
  let argument := Host.Wire.Items [Host.Wire.Words ask.fst.host, Net.number ask.fst.port, Net.limit ask.snd]
  Net.accepted (IO.host ("net.connect", argument))

--| What a `connect` under [`Net.listenOnly`] is told, in `Net.Error.Other`.
def Net.listenOnlyRefusal: Text := "this network only listens (`Net.listenOnly`): code that connects runs on `Net.real`"

--| Runs `prog` on the machine's network, with `connect` for its connects:
--| [`Net.listenOnly`]'s handler, and [`Net.real`]'s but for that.
def Net.onHost (connect: (Net.Address, Duration) → {IO | e} Result Socket Net.Error) (prog: () → {Net, IO | e} a):
    {IO | e} a :=
  handle prog() with
    | return result => result
    | Net.listen ask, resume =>
      let which := match ask.fst with
        | Net.Interface.Loopback => 0
        | Net.Interface.Everywhere => 1
      let argument := Host.Wire.Items [Net.number which, Net.number ask.snd]
      resume (Net.listened (IO.host ("net.listen", argument)))
    | Net.accept listener, resume => resume (Net.accepted (IO.host ("net.accept", Net.number listener.toNumber)))
    | Net.connect ask, resume => resume (connect ask)
    | Net.receive ask, resume =>
      let argument := Host.Wire.Items [Net.number ask.fst.toNumber, Net.limit ask.snd]
      resume (Net.received (IO.host ("net.receive", argument)))
    | Net.send ask, resume =>
      let (socket, pieces, limit) := ask
      let argument :=
        Host.Wire.Items [Net.number socket.toNumber, Host.Wire.Items (pieces.map Host.Wire.Bytes), Net.limit limit]
      resume (Net.sent (IO.host ("net.send", argument)))
    | Net.sendWatching ask, resume =>
      let (socket, pieces, limit) := ask
      let argument :=
        Host.Wire.Items [Net.number socket.toNumber, Host.Wire.Items (pieces.map Host.Wire.Bytes), Net.limit limit]
      resume (Net.sentWatching (pieces.sumBy (.length)) (IO.host ("net.sendWatching", argument)))
    | Net.askedToStop _, resume =>
      resume
        (match IO.host ("stop.asked", Host.Wire.Absent) with
          | Host.Wire.Number (OfNat which) => which == 1
          | _ => False)
    | Net.finishSending socket, resume =>
      let _ := IO.host ("net.finish", Net.number socket.toNumber)
      resume ()
    | Net.close socket, resume =>
      let _ := IO.host ("net.close", Net.number socket.toNumber)
      resume ()
    | Net.stopListening listener, resume =>
      let _ := IO.host ("net.stopListening", Net.number listener.toNumber)
      resume ()

--| Runs `prog` on the machine's network. Every listener and socket it
--| leaves open is closed when the program ends, however it ends. Where
--| there is no network (under `--js`, in the playground) the first
--| operation stops the run; under [`IO.simulate`] `listen`, `accept`,
--| `connect`, `receive`, `send` and `sendWatching` answer `Err (Other …)`,
--| so nothing is ever open.
--|
--| The handler is written out here, not shared with [`Net.listenOnly`]'s:
--| `stitchwort audit` counts a handler's clause only for an operation the
--| program names, so a program that never connects is not listed with
--| `net.connect`, which it would be if the connecting were handed in as a
--| function.
def Net.real (prog: () → {Net, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Net.listen ask, resume =>
      let which := match ask.fst with
        | Net.Interface.Loopback => 0
        | Net.Interface.Everywhere => 1
      let argument := Host.Wire.Items [Net.number which, Net.number ask.snd]
      resume (Net.listened (IO.host ("net.listen", argument)))
    | Net.accept listener, resume => resume (Net.accepted (IO.host ("net.accept", Net.number listener.toNumber)))
    | Net.connect ask, resume => resume (Net.connectOnHost ask)
    | Net.receive ask, resume =>
      let argument := Host.Wire.Items [Net.number ask.fst.toNumber, Net.limit ask.snd]
      resume (Net.received (IO.host ("net.receive", argument)))
    | Net.send ask, resume =>
      let (socket, pieces, limit) := ask
      let argument :=
        Host.Wire.Items [Net.number socket.toNumber, Host.Wire.Items (pieces.map Host.Wire.Bytes), Net.limit limit]
      resume (Net.sent (IO.host ("net.send", argument)))
    | Net.sendWatching ask, resume =>
      let (socket, pieces, limit) := ask
      let argument :=
        Host.Wire.Items [Net.number socket.toNumber, Host.Wire.Items (pieces.map Host.Wire.Bytes), Net.limit limit]
      resume (Net.sentWatching (pieces.sumBy (.length)) (IO.host ("net.sendWatching", argument)))
    | Net.askedToStop _, resume =>
      resume
        (match IO.host ("stop.asked", Host.Wire.Absent) with
          | Host.Wire.Number (OfNat which) => which == 1
          | _ => False)
    | Net.finishSending socket, resume =>
      let _ := IO.host ("net.finish", Net.number socket.toNumber)
      resume ()
    | Net.close socket, resume =>
      let _ := IO.host ("net.close", Net.number socket.toNumber)
      resume ()
    | Net.stopListening listener, resume =>
      let _ := IO.host ("net.stopListening", Net.number listener.toNumber)
      resume ()

--| [`Net.real`] for a program that only listens: every operation is the
--| machine's but `connect`, which answers `Err (Other why)` with
--| [`Net.listenOnlyRefusal`] and asks nothing of the machine. So a program
--| whose only network is this one can't call out, and `stitchwort audit`
--| says so: its list has no `net.connect`. [`Http.serve`] runs on it.
--|
--| It answers the `Net` that `prog`'s own type names. What `prog` performs
--| for its caller, in `e`, passes by to the handlers further out, and that
--| may be `Net` too: a route's handler that connects does so on the
--| [`Net.real`] that `main` has put round the server, and a `main` without
--| one doesn't compile. So a service calls out only if its `main` says so.
def Net.listenOnly (prog: () → {Net, IO | e} a): {IO | e} a :=
  Net.onHost (_ => Err (Net.Error.Other Net.listenOnlyRefusal)) prog

--| Asks for a clean stop. As it is, a signal that ends a program (SIGTERM,
--| which `docker stop` and `kill` send, or SIGINT, Ctrl-C; SIGHUP, a
--| terminal closing, and SIGQUIT, Ctrl-\, count too) ends it at once,
--| whatever it was doing. After this the first one asks instead:
--| every `accept` from then on answers `Err Stopping`, at once if it was
--| waiting, and a `Clock.pause` ends early. A serving loop that leaves on
--| `Stopping` so finishes the caller it has, takes no other, and returns;
--| `main` returns, what was printed is written out, and the program's
--| status is its own (0). A `receive` isn't interrupted: its time limit is
--| its own. A loop that would wait long in one asks
--| [`Net.askedToStop`] between shorter ones. A `send` isn't interrupted
--| either, but none outlasts `within`: one under way at the signal, or begun
--| after it, goes on until its own limit or `within` after the signal,
--| whichever is sooner. It is `Ok` if the caller has taken every byte by
--| then, and `TooSlow` if not; then there is only time to close the socket
--| and return. A `connect` is as a `send`, and `TimedOut` if it isn't made by
--| then; but the system's lookup of a name can't be told of the signal, and
--| one under way goes on to the connect's own limit.
--|
--| The program has `within` to do that, at most a day, and a second more
--| for `main` to return in. If it is still
--| running then, or a second signal comes, it is ended as a signal always
--| ended it (a shell sees 143 for SIGTERM). A signal within a fifth of a
--| second of the first is the first again. "Still running" is the whole
--| program: one that goes on to other work after its serving loop returns
--| is ended at the limit too. And once asked, no `Clock.pause` waits, so
--| a loop of the program's own that pauses and tries again, without an
--| `accept` to tell it to stop, runs hot until the limit.
--|
--| [`Http.serve`] calls this. Under [`IO.simulate`] it does nothing; where
--| there are no sockets (`--js`, the playground) it stops the run with
--| "this runner can't perform `stop.heed`".
def Net.stopCleanly (within: Duration): {IO} () :=
  let _ := IO.host ("stop.heed", Net.limit within)
  ()

-- Scripted callers

--| What a scripted caller does next, as the program receives from it. A
--| caller with no step left says nothing: the receive times out.
type Net.Step =
  | Says (bytes: Bytes) -- these bytes arrive, at most 64 KiB of them at a receive, as on a real network; with no bytes, nothing
  | Waits (length: Duration) -- the caller does nothing for this long: a receive with a shorter limit times out, and what is left of the wait is for the next
  | HangsUp -- the caller has hung up: `Closed`, from now on
  | Resets -- the connection is reset: `PeerGone`, from now on, for a `receive` and for a `send`

--| `bytes` as a caller's steps, arriving `size` at a time (the last piece
--| may be shorter): a real network cuts what a caller says anywhere, so a
--| reader is tested with pieces of one byte as well as the whole. A `size`
--| of 0 is 1.
def Net.Step.inPieces (size: Nat) (bytes: Bytes): List Net.Step :=
  Net.Step.cut (if size == 0 then 1 else size) bytes bytes.length

--| [`Net.Step.inPieces`], for at most `fuel` pieces of at least a byte.
def Net.Step.cut (size: Nat) (bytes: Bytes): (fuel: Nat) → List Net.Step
  | 0 => []
  | Succ fuel =>
    if bytes.length == 0 then [] else [Net.Step.Says (bytes.take size), ..Net.Step.cut size (bytes.drop size) fuel]

--| What a receive that waits at most `limit` microseconds finds of a
--| caller with the steps `left`: the answer, the steps left after it, and
--| how long it waited, in microseconds.
def Net.Step.receive (limit: Nat): (left: List Net.Step) → (Result Net.Received Net.Error, List Net.Step, Nat)
  | [] => (Ok Net.Received.TimedOut, [], limit)
  | [Net.Step.Says bytes, ..rest] =>
    if bytes.length == 0 then Net.Step.receive limit rest
    else if bytes.length > 65536 then
      (Ok (Net.Received.Arrived (bytes.take 65536)), [Net.Step.Says (bytes.drop 65536), ..rest], 0)
    else (Ok (Net.Received.Arrived bytes), rest, 0)
  | [Net.Step.Waits length, ..rest] =>
    if length.toMicros <= limit then
      let (answer, after, waited) := Net.Step.receive (limit - length.toMicros) rest
      (answer, after, length.toMicros + waited)
    else (Ok Net.Received.TimedOut, [Net.Step.Waits (Duration.ofMicros (length.toMicros - limit)), ..rest], limit)
  | [Net.Step.HangsUp, ..rest] => (Ok Net.Received.Closed, [Net.Step.HangsUp, ..rest], 0)
  | [Net.Step.Resets, ..rest] => (Err Net.Error.PeerGone, [Net.Step.Resets, ..rest], 0)

--| What a wait of at most `limit` microseconds for a caller with the steps
--| `left` to do something comes to: whether there is something to receive
--| by its end, the steps left then, and how long it waited.
def Net.Step.await (limit: Nat): (left: List Net.Step) → (Bool, List Net.Step, Nat)
  | [] => (False, [], limit)
  | [Net.Step.Waits length, ..rest] =>
    if length.toMicros ≤ limit then
      let (something, after, waited) := Net.Step.await (limit - length.toMicros) rest
      (something, after, length.toMicros + waited)
    else (False, [Net.Step.Waits (Duration.ofMicros (length.toMicros - limit)), ..rest], limit)
  | [Net.Step.Says bytes, ..rest] =>
    if bytes.length == 0 then Net.Step.await limit rest else (True, [Net.Step.Says bytes, ..rest], 0)
  | left => (True, left, 0)

--| Whether a caller with the steps `left` has said bytes that haven't
--| been received: those before its next `Waits`, which have arrived.
def Net.Step.unsaid: (left: List Net.Step) → Bool
  | [] => False
  | [Net.Step.Says bytes, ..rest] => bytes.length > 0 || Net.Step.unsaid rest
  | [Net.Step.Waits _, .._] => False
  | [Net.Step.HangsUp, .._] => False
  | [Net.Step.Resets, .._] => False

--| A scripted caller as the test finds it afterwards: the steps it never
--| got to, what the program sent it, whether the program said it had
--| finished sending ([`Net.finishSending`]), whether it left the caller open, and
--| whether it closed the caller with bytes that had arrived (those before
--| the caller's next `Waits`) not received. On a real network that close
--| is a reset, and the caller can lose the answer it was just sent: a
--| server reads to the caller's end before closing, and a test holds it to
--| that with `reset`. `connectedTo` is where the program asked `connect` to
--| reach, for a peer it connected to, and `None` for a caller it accepted.
type Net.Caller = {
  left: List Net.Step,
  got: List Bytes,
  finishedSending: Bool,
  open: Bool,
  reset: Bool,
  connectedTo: Option Net.Address
}

--| Failures for [`Net.scriptedWith`] to answer with, where
--| [`Net.scripted`] always succeeds.
type Net.Faults = {
  listen: Option Net.Error, -- every `listen` answers this error
  accept: List Net.Error, -- the first `accept`s answer these, one each, before any caller connects
  send: Option Net.Error, -- every `send` and `sendWatching` answers this error, and the caller gets nothing
  stopAfter: Option Nat := None, -- the program is asked to stop as this caller connects (counting from 1): `askedToStop` is `True` from then on, later callers never connect, and the next `accept` answers `Stopping`
  stopAt: Option Duration := None, -- under [`Net.scriptedTimed`], the program is asked to stop once its clock has run this long, whatever it is doing: `askedToStop` is `True` from then on and every `accept` answers `Stopping`; without a clock it is never asked this way
  stopWithin: Option Duration := None, -- under [`Net.scriptedTimed`], the `within` the program gives [`Net.stopCleanly`], which the script can't see: once it is asked to stop, no `send` or `connect` waits longer than this after the asking, as on the real network; with `None` each has only its own limit
  room: Option Nat := None, -- each caller takes this many bytes in all and then no more: a send past that sends what fits and waits, a `send` until its limit (`TooSlow`) and a `sendWatching` until the caller's next step, if that is sooner
  connect: List Net.Error := [] -- the first `connect`s answer these, one each, before any reaches a peer; a `TimedOut` takes the connect's whole limit on the clock of [`Net.scriptedTimed`]
}

--| No failures: what [`Net.scripted`] runs with.
def Net.Faults.none: Net.Faults := { listen = None, accept = [], send = None }

--| The callers who connect before the program is asked to stop.
def Net.Faults.intime (faults: Net.Faults) (callers: List (List Net.Step)): List (List Net.Step) :=
  match faults.stopAfter with
    | Some count => callers.take count
    | None => callers

--| Whether the program has been asked to stop, when `connected` callers
--| have connected: from the moment caller `stopAfter` does.
def Net.Faults.asked (faults: Net.Faults) (connected: Nat): Bool := match faults.stopAfter with
  | Some count => count ≤ connected
  | None => False

--| How long a `send` or `connect` begun at `now` with the limit `limit` may
--| wait: no longer than `stopWithin` after the program is asked to stop.
--| That is at `stopAt` or at `askedAt`, when the caller of `stopAfter`
--| connected, whichever is sooner. `stopAt` may still be to come: it then
--| cuts short a wait that would go on past it for too long.
def Net.Faults.allowed (faults: Net.Faults) (askedAt: Option Duration) (now limit: Duration): Duration :=
  match faults.stopWithin with
    | None => limit
    | Some within =>
      let ends := [faults.stopAt, askedAt].filterMap (.map (.toMicros + within.toMicros))
      Duration.ofMicros (ends.foldLeft limit.toMicros (left end => Nat.min left (end - now.toMicros)))

--| Where [`Net.scripted`] is in its script: the port of each listener, in
--| order, a listener's number being its place (`None` once it has
--| stopped); the failures `accept` has yet to answer, and those `connect`
--| has; the callers yet to connect or be connected to; those who have,
--| in order, a socket's number being its caller's place; and when the
--| caller of `stopAfter` connected, where [`Net.Faults.allowed`] needs it.
type Net.World = {
  ports: List (Option Nat),
  refusals: List Net.Error,
  unreachable: List Net.Error,
  toCome: List (List Net.Step),
  callers: List Net.Caller,
  askedAt: Option Duration,
  hearing: List (Bytes → List Net.Step) -- [`Net.answering`]'s peers, by the number of the socket each is on
}

--| What the peer on socket `number` has to do having heard `heard`: nothing
--| for a scripted caller that isn't listening.
def Net.World.replies (world: Net.World) (number: Nat) (heard: Bytes): List Net.Step :=
  match List.get world.hearing number with
    | Some peer => peer heard
    | None => []

--| The next caller yet to come, with the steps `steps`, joins: by `accept`,
--| or by a `connect` to `connectedTo`. Its socket, and the world with it
--| in, the callers still to come being `later`.
def Net.World.join (world: Net.World) (steps: List Net.Step)
    (later: List (List Net.Step)) (connectedTo: Option Net.Address):
    (Socket, Net.World) :=
  let first := steps ++ world.replies world.callers.length Bytes.empty
  (
    Socket.fromNumber world.callers.length,
    { world |
      toCome = later,
      callers = world.callers
        ++ [{ left = first, got = [], finishedSending = False, open = True, reset = False, connectedTo }]
    }
  )

--| What a `connect` to `address` within `limit` answers, the world after
--| it, and how long it waited, in microseconds. As on the real network, a
--| port over 65535 is `Other`, whatever else is so, and then a limit of
--| zero is `TimedOut`; neither uses up a failure of the script or reaches
--| a peer. Otherwise the script's next failure, if it has one (a
--| `TimedOut` waits the whole limit), or the next peer, or `Refused` when
--| none is left.
def Net.World.connect (world: Net.World) (address: Net.Address) (limit: Duration):
    (Result Socket Net.Error, Net.World, Nat) :=
  if address.port > 65535 then (Err (Net.Error.Other "${address.port} is not a port: the largest is 65535"), world, 0)
  else if limit.toMicros == 0 then (Err Net.Error.TimedOut, world, 0)
  else
    match world.unreachable, world.toCome with
      | [Net.Error.TimedOut, ..later], _ => (Err Net.Error.TimedOut, { world | unreachable = later }, limit.toMicros)
      | [error, ..later], _ => (Err error, { world | unreachable = later }, 0)
      | [], [] => (Err Net.Error.Refused, world, 0)
      | [], [steps, ..rest] =>
        let joined := world.join steps rest (Some address)
        (Ok joined.fst, joined.snd, 0)

--| A port over 65535 is refused as no port, and the world is as it was:
--| no failure of the script is used and no peer reached.
theorem Net.World.connectNoPort ∀ (world: Net.World) (address: Net.Address) (limit: Duration)
    (over: address.port > 65535):
    world.connect address limit
      = (Err (Net.Error.Other "${address.port} is not a port: the largest is 65535"), world, 0) :=
  rewrite over

--| With no failure scripted and no peer left, a connect to a real port,
--| with time allowed, is refused, and the world is as it was.
theorem Net.World.connectNobody ∀ (world: Net.World) (address: Net.Address) (limit: Duration)
    (port: (address.port > 65535) = False)
    (time: (limit.toMicros == 0) = False)
    (reachable: world.unreachable = [])
    (nobody: world.toCome = []):
    world.connect address limit = (Err Net.Error.Refused, world, 0) :=
  rewrite port, time, reachable, nobody

--| The socket of a peer that joins is numbered by how many joined before.
theorem Net.World.joinSocket ∀ (world: Net.World) (steps: List Net.Step)
    (later: List (List Net.Step)) (connectedTo: Option Net.Address):
    (world.join steps later connectedTo).fst = Socket.fromNumber world.callers.length :=
  byComputing

--| With no failure scripted, a connect to a real port, with time allowed,
--| reaches the next peer: the answer is a socket, numbered by how many
--| joined before.
theorem Net.World.connectReaches ∀ (world: Net.World) (address: Net.Address) (limit: Duration)
    (steps: List Net.Step) (later: List (List Net.Step))
    (port: (address.port > 65535) = False)
    (time: (limit.toMicros == 0) = False)
    (reachable: world.unreachable = [])
    (next: world.toCome = [steps, ..later]):
    (world.connect address limit).fst = Ok (Socket.fromNumber world.callers.length) :=
  rewrite port, time, reachable, next

--| Whether `listener` is one this world made and has since stopped. One
--| it never made is not: a test may accept from `Listener.fromNumber 0`
--| without listening.
def Net.World.stopped (world: Net.World) (listener: Listener): Bool := match List.get world.ports listener.toNumber with
  | Some None => True
  | _ => False

--| The world with `socket`'s caller changed by `to`.
def Net.World.change (world: Net.World) (socket: Socket) (to: Net.Caller → Net.Caller): Net.World := { world |
  callers = world.callers.withIndex.map (pair => if pair.fst == socket.toNumber then to pair.snd else pair.snd)
}

--| The first port from `candidate` up that no listener of `ports` has,
--| looking at most `fuel` ports on: one more than there are listeners
--| always finds one.
def Net.World.freePort (ports: List (Option Nat)) (candidate: Nat): (fuel: Nat) → Nat
  | 0 => candidate
  | Succ fuel =>
    if ports.any (held => held == Some candidate) then Net.World.freePort ports (candidate + 1) fuel else candidate

--| What a `listen` on the port `asked` for answers, and the world after
--| it: a free port from 49152 up when asked for 0, `PortInUse` for a port
--| that a listener of this world has, and `Other` for one over 65535.
def Net.World.listen (world: Net.World) (asked: Nat): (Result Net.Listening Net.Error, Net.World) :=
  let port := if asked == 0 then Net.World.freePort world.ports 49152 (world.ports.length + 1) else asked
  if port > 65535 then (Err (Net.Error.Other "${port} is not a port: the largest is 65535"), world)
  else if world.ports.any (held => held == Some port) then (Err Net.Error.PortInUse, world)
  else
    (
      Ok { listener = Listener.fromNumber world.ports.length, port = port },
      { world | ports = world.ports ++ [Some port] }
    )

--| What a `receive` from `socket` that waits at most `limit` answers, the
--| world after it, and how long it waited, in microseconds.
def Net.World.receive (world: Net.World) (socket: Socket) (limit: Duration):
    (Result Net.Received Net.Error, Net.World, Nat) :=
  match List.get world.callers socket.toNumber with
    | None => (Err Net.Error.Stale, world, 0)
    | Some caller =>
      if caller.open then
        let (answer, left, waited) := Net.Step.receive limit.toMicros caller.left
        (answer, world.change socket (c => { c | left = left }), waited)
      else (Err Net.Error.Stale, world, 0)

--| What a `send` of `pieces` to `socket` answers, and the world after it:
--| `PeerGone` once the program has finished sending, or when the caller's
--| next step is to reset.
def Net.World.send (world: Net.World) (socket: Socket) (pieces: List Bytes): (Result () Net.Error, Net.World) :=
  match List.get world.callers socket.toNumber with
    | None => (Err Net.Error.Stale, world)
    | Some caller =>
      if !caller.open then (Err Net.Error.Stale, world)
      else if caller.finishedSending then (Err Net.Error.PeerGone, world)
      else
        match caller.left with
          | [Net.Step.Resets, .._] => (Err Net.Error.PeerGone, world)
          | _ =>
            let got := caller.got ++ pieces
            let before := (world.replies socket.toNumber (Bytes.concat caller.got)).length
            let more := (world.replies socket.toNumber (Bytes.concat got)).drop before
            (Ok (), world.change socket (c => { c | got, left = c.left ++ more }))

--| How many of `pieces`' bytes `socket`'s caller has room for, if it hasn't
--| room for them all, when each caller takes `room` bytes.
def Net.World.fits (world: Net.World) (room: Option Nat) (socket: Socket) (pieces: List Bytes): Option Nat :=
  match (room, List.get world.callers socket.toNumber) with
    | (Some most, Some caller) =>
      let left := most - caller.got.sumBy (.length)
      if pieces.sumBy (.length) ≤ left then None else Some left
    | _ => None

--| What a send of `pieces` to `socket` within `limit` answers when each
--| caller takes `room` bytes, the world after it, and how long it waited,
--| in microseconds: a `sendWatching`, or with `watching` false a `send`,
--| which is never `Part`. With room it is [`Net.World.send`], and `Whole`.
def Net.World.sendWithin (world: Net.World) (room: Option Nat) (watching: Bool) (socket: Socket)
    (pieces: List Bytes) (limit: Duration):
    (Result Net.Sent Net.Error, Net.World, Nat) :=
  match world.fits room socket pieces with
    | None =>
      let (answer, after) := world.send socket pieces
      (answer.map (_ => Net.Sent.Whole), after, 0)
    | Some taken =>
      match world.send socket [(Bytes.concat pieces).take taken] with
        | (Err error, after) => (Err error, after, 0)
        | (Ok _, after) =>
          if ¬watching then (Err Net.Error.TooSlow, after, limit.toMicros)
          else
            let steps := match List.get after.callers socket.toNumber with
              | Some caller => caller.left
              | None => []
            let (something, left, waited) := Net.Step.await limit.toMicros steps
            let answer := match left with
              | [Net.Step.Resets, .._] => Err Net.Error.PeerGone
              | _ => if something then Ok (Net.Sent.Part taken) else Err Net.Error.TooSlow
            (answer, after.change socket (c => { c | left }), waited)

--| Where every caller takes all it is sent, a `sendWatching` is a `send`: it
--| answers `Whole` where that answers `Ok`, the same error where it fails,
--| leaves the same world, and waits for nothing.
theorem Net.World.sendWatchingIsSend ∀ (world: Net.World) (watching: Bool) (socket: Socket)
    (pieces: List Bytes) (limit: Duration):
    world.sendWithin None watching socket pieces limit
      = ((world.send socket pieces).fst.map (_ => Net.Sent.Whole), (world.send socket pieces).snd, 0) :=
  byComputing

--| [`Net.scriptedWith`], with what a wait does: `pause` is performed with
--| the time each `receive` waited, and each send for want of room; a send
--| that `faults` makes `TooSlow` waits its whole limit. [`Net.scriptedWith`] passes one that
--| does nothing, and [`Net.scriptedTimed`] the clock's. `clock` reads the
--| time, if there is one, for `faults.stopAt` and `faults.stopWithin`, and is
--| read only where one of them is given: a reading can move the clock
--| ([`Clock.ticking`]). `hearing` holds
--| [`Net.answering`]'s peers, one for each caller, or none.
def Net.scriptedOn (pause: Duration → {e} ()) (clock: Option (() → {e} Duration)) (faults: Net.Faults)
    (callers: List (List Net.Step)) (hearing: List (Bytes → List Net.Step)) (prog: () → {Net | e} a):
    {e} (a, List Net.Caller) :=
  let stopAsked: () → {e} Bool := _ =>
    match clock, faults.stopAt with
      | Some now, Some at => at.toMicros ≤ (now ()).toMicros
      | _, _ => False
  let allowed: Net.World → Duration → {e} Duration := world limit =>
    match clock, faults.stopWithin with
      | Some now, Some _ => faults.allowed world.askedAt (now ()) limit
      | _, _ => limit
  -- `world`, with the time if the caller who has just joined is the one the stop is asked with.
  let joined: Net.World → {e} Net.World := world =>
    match clock, faults.stopWithin, world.askedAt with
      | Some now, Some _, None if faults.asked world.callers.length => { world | askedAt = Some (now ()) }
      | _, _, _ => world
  let run: Net.World → {e} (a, List Net.Caller) :=
    handle prog() with
      | return result => world => (result, world.callers)
      | Net.listen ask, resume => world =>
        match faults.listen with
          | Some error => resume (Err error) world
          | None =>
            let answer := world.listen ask.snd
            resume answer.fst answer.snd
      | Net.accept listener, resume => world =>
        let asked := stopAsked ()
        match world.refusals, world.toCome with
          | _, _ if asked ∧ ¬world.stopped listener => resume (Err Net.Error.Stopping) world
          | [error, ..later], _ => resume (Err error) { world | refusals = later }
          | [], _ if world.stopped listener => resume (Err Net.Error.Stale) world
          | [], [] => resume (Err Net.Error.Stopping) world
          | [], [steps, ..rest] =>
            let (socket, after) := world.join steps rest None
            resume (Ok socket) (joined after)
      | Net.connect ask, resume => world =>
        let (answer, after, waited) := world.connect ask.fst (allowed world ask.snd)
        pause (Duration.ofMicros waited)
        resume answer (joined after)
      | Net.receive ask, resume => world =>
        let (answer, after, waited) := world.receive ask.fst ask.snd
        pause (Duration.ofMicros waited)
        resume answer after
      | Net.send ask, resume => world =>
        let (socket, pieces, limit) := ask
        match faults.send with
          | Some Net.Error.TooSlow =>
            pause (allowed world limit)
            resume (Err Net.Error.TooSlow) world
          | Some error => resume (Err error) world
          | None =>
            match faults.room with
              | None =>
                let answer := world.send socket pieces
                resume answer.fst answer.snd
              | room =>
                let (answer, after, waited) := world.sendWithin room False socket pieces (allowed world limit)
                pause (Duration.ofMicros waited)
                resume (answer.map (_ => ())) after
      | Net.sendWatching ask, resume => world =>
        let (socket, pieces, limit) := ask
        match faults.send with
          | Some Net.Error.TooSlow =>
            pause (allowed world limit)
            resume (Err Net.Error.TooSlow) world
          | Some error => resume (Err error) world
          | None =>
            let (answer, after, waited) := world.sendWithin faults.room True socket pieces (allowed world limit)
            pause (Duration.ofMicros waited)
            resume answer after
      | Net.askedToStop _, resume => world =>
        resume (if faults.asked world.callers.length then True else stopAsked ()) world
      | Net.finishSending socket, resume => world =>
        resume () (world.change socket (c => if c.open then { c | finishedSending = True } else c))
      | Net.close socket, resume => world =>
        resume ()
          (world.change socket (c => { c | open = False, reset = c.reset || (c.open && Net.Step.unsaid c.left) }))
      | Net.stopListening listener, resume => world =>
        resume () { world |
          ports = world.ports.withIndex.map (pair => if pair.fst == listener.toNumber then None else pair.snd)
        }
  run {
    ports = [],
    refusals = faults.accept,
    unreachable = faults.connect,
    toCome = faults.intime callers,
    callers = [],
    -- With `stopAfter = Some 0` it is asked from the start. Not `joined`, which reads the clock.
    askedAt = if faults.asked 0 then Some (Duration.ofMicros 0) else None,
    hearing
  }

--| [`Net.scripted`] with failures: `listen` and `send` answer the error
--| `faults` gives each, if it gives one, and the first `accept`s answer the
--| errors of `faults.accept`, one each, before the callers start to connect;
--| the first `connect`s answer those of `faults.connect` likewise.
--| With `faults.stopAfter` the program is asked to stop while it serves
--| that caller: as on the real network, it finds out at its next `accept`,
--| which answers `Stopping`, and the callers after never connect.
def Net.scriptedWith (faults: Net.Faults) (callers: List (List Net.Step)) (prog: () → {Net | e} a):
    {e} (a, List Net.Caller) :=
  Net.scriptedOn (_ => ()) None faults callers [] prog

--| [`Net.scriptedWith`] on the program's clock, for a loop that keeps a
--| limit on a whole request by reading `Clock.elapsed`: each `receive`
--| pauses the clock ([`Clock.pause`]) for as long as it waited, which is
--| its whole limit when it times out and a caller's `Waits` steps
--| otherwise. Under [`Clock.fixed`] or [`Clock.ticking`] no real time
--| passes, `elapsed` moves on, and so a caller who is silent, or who says a
--| little every so often, runs the loop to its limit. A `send` that
--| `faults` makes `TooSlow` takes its whole limit too. With
--| `faults.stopAt` the program is asked to stop once `Clock.elapsed`
--| reaches it: in the middle of a request, if that is where the clock is.
--| The script isn't told how long the program's [`Net.stopCleanly`] allows:
--| give it as `faults.stopWithin`, and from the asking on a `send` or
--| `connect` waits no longer than that, whatever its own limit.
def Net.scriptedTimed (faults: Net.Faults) (callers: List (List Net.Step)) (prog: () → {Net, Clock | e} a):
    {Clock | e} (a, List Net.Caller) :=
  Net.scriptedOn (length => Clock.pause length) (Some (() => Clock.elapsed ())) faults callers [] prog

--| Runs `prog` against scripted callers, and gives back with its result
--| what became of each caller who connected. The callers connect in order,
--| one at each `accept`, whichever listener it names, but for one that has
--| been stopped, which is `Stale`; when none is left
--| `accept` answers `Err Stopping`, as it does when a service is asked to
--| stop, so a serving loop ends. No time passes: a time limit is met only
--| by a caller with nothing left to say, or one whose `Waits` is longer,
--| and it is met at every `receive`, so a loop that tries again after
--| `TimedOut` needs a bound of its own, or [`Net.scriptedTimed`]. `listen`
--| succeeds on a port no listener of the script has, `send` fails only
--| after `finishSending` or to a caller about to reset
--| ([`Net.scriptedWith`] makes them fail), and a socket that has been
--| closed is `Stale`. After `finishSending` the caller is still open and
--| its remaining steps can still be received.
--|
--| A `connect` reaches the next caller as an `accept` does, whatever
--| address it names ([`Net.Caller`]'s `connectedTo` says which, for the test
--| to check), and when none is left it answers `Err Refused`. With a limit
--| of zero it is `TimedOut`, as on the real network.
--| [`Net.scriptedWith`]'s `connect` makes the first ones fail.
def Net.scripted (callers: List (List Net.Step)) (prog: () → {Net | e} a): {e} (a, List Net.Caller) :=
  Net.scriptedWith Net.Faults.none callers prog

--| Everything the program sent a scripted caller, as text, with U+FFFD
--| where it isn't UTF-8: what a test compares.
def Net.Caller.heard (caller: Net.Caller): Text := (Bytes.concat caller.got).toTextLossy

-- Peers that hear and answer, for testing a client

--| Runs `prog` against peers that answer what they hear, and gives back
--| with its result what became of each connection, as [`Net.scripted`]
--| does. A connection is what `connect` gives, or `accept`: the peers are
--| reached in order, whatever address a `connect` names.
--|
--| A peer is a function from everything the program has sent on its
--| connection, joined, to everything it has done by then: `[]` to keep
--| waiting, [`Net.Step.Says`] to answer, [`Net.Step.HangsUp`] to close. It is
--| asked when the connection is made, with no bytes (a peer that speaks
--| first says so there), and after each `send`; what it has added since the
--| last time joins the steps still to be received. What it gives for more
--| bytes must start with what it gave for fewer: it can't take anything
--| back. Because it sees the bytes and not the writes, how the program's
--| `send`s cut them makes no difference: a peer has heard enough when the
--| bytes it has make a whole message.
--|
--| A receive from a peer that has nothing more to say answers `TimedOut`, as
--| with any scripted caller. [`Net.expecting`] is the common case, a list of
--| what to expect and what to answer.
--|
--|   import Std (Bytes, Duration, Listener, Net, Result)
--|
--|   -- Hangs up on anyone who says "bye", once it has heard all of it.
--|   def doorman (heard: Bytes): List Net.Step :=
--|     if heard == "bye".utf8 then [Net.Step.HangsUp] else []
--|
--|   def leave (): {Net} Bool := match Net.accept (Listener.fromNumber 0) with
--|     | Err _ => False
--|     | Ok socket =>
--|       let _ := Net.send (socket, ["b".utf8, "ye".utf8], Duration.ofSeconds 1)
--|       Net.receive (socket, Duration.ofSeconds 1) == Ok Net.Received.Closed
--|
--|   test "hung up on" := (Net.answering [doorman] leave).fst
def Net.answering (peers: List (Bytes → List Net.Step)) (prog: () → {Net | e} a): {e} (a, List Net.Caller) :=
  Net.scriptedOn (_ => ()) None Net.Faults.none (peers.map (_ => [])) peers prog

--| [`Net.answering`] with failures and on the program's clock, as
--| [`Net.scriptedTimed`] is to [`Net.scripted`].
def Net.answeringTimed (faults: Net.Faults) (peers: List (Bytes → List Net.Step)) (prog: () → {Net, Clock | e} a):
    {Clock | e} (a, List Net.Caller) :=
  Net.scriptedOn (length => Clock.pause length) (Some (() => Clock.elapsed ())) faults (peers.map (_ => [])) peers prog

--| One turn of a scripted conversation: the peer waits until it has heard
--| `hears`, then does `does`. With nothing to hear it does it at once.
type Net.Exchange = { hears: Bytes, does: List Net.Step }

--| The exchange for a protocol of text: hears `hears`, answers `says`.
def Net.Exchange.text (hears says: Text): Net.Exchange := { hears = hears.utf8, does = [Net.Step.Says says.utf8] }

--| The peer, for [`Net.answering`], that takes `exchanges` in order. It
--| hangs up as soon as what it has heard can't become what it expects, or
--| goes on past the last exchange.
def Net.Exchange.peer: (exchanges: List Net.Exchange) → (heard: Bytes) → List Net.Step
  | [], heard => if heard.isEmpty then [] else [Net.Step.HangsUp]
  | [next, ..later], heard =>
    let length := next.hears.length
    if heard.take length == next.hears then next.does ++ Net.Exchange.peer later (heard.drop length)
    else if next.hears.take heard.length == heard then []
    else [Net.Step.HangsUp]

--| Where a conversation left its script.
type Net.Unexpected = {
  connection: Nat, -- counting from 1
  exchange: Nat, -- counting from 1; one past the last when the peer expected nothing more
  expected: Bytes, -- what the peer was waiting for; no bytes when nothing more
  heard: Bytes -- what it heard instead, from where this exchange began; only the start of `expected` if the program stopped short
}

--| Where `heard`, all a connection sent, leaves `exchanges`, the first of
--| which is number `exchange`.
def Net.Exchange.departure (connection: Nat):
    (exchanges: List Net.Exchange) → (exchange: Nat) → (heard: Bytes) → Option Net.Unexpected
  | [], exchange, heard => if heard.isEmpty then None else Some { connection, exchange, expected = Bytes.empty, heard }
  | [next, ..later], exchange, heard =>
    let length := next.hears.length
    if heard.take length == next.hears then Net.Exchange.departure connection later (exchange + 1) (heard.drop length)
    else Some { connection, exchange, expected = next.hears, heard }

--| How the connections of a test departed from `script`, one list of
--| exchanges for each: at most one [`Net.Unexpected`] a connection, and
--| none when each was made and sent exactly what was expected. A
--| connection never made has been heard to say nothing. For
--| [`Net.answeringTimed`]; [`Net.expecting`] does this itself.
def Net.Exchange.unexpected (script: List (List Net.Exchange)) (callers: List Net.Caller): List Net.Unexpected :=
  script.withIndex.filterMap ((index, exchanges) =>
    let heard := match List.get callers index with
      | Some caller => Bytes.concat caller.got
      | None => Bytes.empty
    Net.Exchange.departure (index + 1) exchanges 1 heard)

--| Runs `prog` against peers that keep to `script`, one list of exchanges
--| for each connection, in the order they are accepted, and gives back with
--| its result where the program didn't keep to it: compare that with `[]`,
--| and a test that fails shows what was expected and what was heard. A peer
--| that hears something else hangs up, so the program sees `Closed`; one
--| that is still waiting, or has nothing more to say, is silent, and a
--| receive from it answers `TimedOut`.
--|
--|   import Std (Duration, List, Listener, Net, Result)
--|
--|   def ping (): {Net} Bool := match Net.accept (Listener.fromNumber 0) with
--|     | Err _ => False
--|     | Ok socket =>
--|       let _ := Net.send (socket, ["PING\n".utf8], Duration.ofSeconds 1)
--|       Net.receive (socket, Duration.ofSeconds 1) == Ok (Net.Received.Arrived "PONG\n".utf8)
--|
--|   test "ping, pong" := Net.expecting [[Net.Exchange.text "PING\n" "PONG\n"]] ping == (True, [])
def Net.expecting (script: List (List Net.Exchange)) (prog: () → {Net | e} a): {e} (a, List Net.Unexpected) :=
  let (result, callers) := Net.answering (script.map Net.Exchange.peer) prog
  (result, Net.Exchange.unexpected script callers)

-- An echo service, for the tests below: the loops take a number of turns
-- because a test calls them; a real server's loops are `Partial`.

--| Sends back whatever arrives from `socket`, for at most `turns` receives,
--| until the caller hangs up, is quiet for five seconds or is gone; then
--| closes the socket.
@[allow "arbitrary-fuel"] -- how many receives a test lets it answer; it closes the socket after the last
def Net.echo (socket: Socket): (turns: Nat) → {Net} ()
  | 0 => Net.close socket
  | Succ turns =>
    let Ok (Net.Received.Arrived bytes) := Net.receive (socket, Duration.ofSeconds 5) else Net.close socket
    match Net.send (socket, [bytes], Duration.ofSeconds 5) with
      | Ok _ => Net.echo socket turns
      | Err _ => Net.close socket

--| Echoes to one caller at a time, for at most `callers` of them, until
--| `accept` says to stop; then stops listening.
@[allow "arbitrary-fuel"] -- how many callers a test lets it serve; it stops listening after the last
def Net.serveEcho (listener: Listener): (callers: Nat) → {Net} ()
  | 0 => Net.stopListening listener
  | Succ callers =>
    match Net.accept listener with
      | Err _ => Net.stopListening listener
      | Ok socket =>
        Net.echo socket 100
        Net.serveEcho listener callers

--| An echo service on the loopback interface: whether it could listen.
def Net.echoService (port: Nat) (): {Net} Bool := match Net.listen (Net.Interface.Loopback, port) with
  | Err _ => False
  | Ok listening =>
    Net.serveEcho listening.listener 100
    True

test "Net.scripted: a caller who says two things and hangs up hears both, and is closed" :=
  let callers :=
    (Net.scripted
      [[Net.Step.Says "hello".utf8, Net.Step.Says " world".utf8, Net.Step.HangsUp]]
      (Net.echoService 8080)).snd
  callers.map (.heard) == ["hello world"] ∧ callers.map (.open) == [False]

test "Net.scripted: the peer sends these bytes, then goes silent: the time limit closes it" :=
  let callers := (Net.scripted [[Net.Step.Says "GET /".utf8]] (Net.echoService 8080)).snd
  callers.map (.heard) == ["GET /"] ∧ callers.map (.open) == [False]

test "Net.scripted: two callers, one after the other; the second is reset mid-way" :=
  let callers :=
    (Net.scripted
      [
        [Net.Step.Says "a".utf8, Net.Step.HangsUp],
        [Net.Step.Says "b".utf8, Net.Step.Resets, Net.Step.Says "never".utf8]
      ]
      (Net.echoService 8080)).snd
  callers.map (.heard) == ["a", ""] ∧ callers.map (.left.length) == [1, 2]

test "Net.scripted: a socket used after it is closed is stale" :=
  (Net.scripted [[Net.Step.Says "x".utf8]] (() =>
    match Net.accept (Listener.fromNumber 0) with
      | Err _ => False
      | Ok socket =>
        Net.close socket
        match (Net.receive (socket, Duration.ofMillis 1), Net.send (socket, ["y".utf8], Duration.ofMillis 1)) with
          | (Err Net.Error.Stale, Err Net.Error.Stale) => True
          | _ => False)).fst

test "Net.scripted: listen gives the port asked for, and with no caller accept says to stop" :=
  (Net.scripted [] (() =>
    match Net.listen (Net.Interface.Everywhere, 8080) with
      | Err _ => False
      | Ok listening =>
        match Net.accept listening.listener with
          | Err Net.Error.Stopping => listening.port == 8080
          | _ => False)).fst

test "Net.errorOf: a code it knows, the system's words for the rest, and never a wrong value" :=
  let answer := (code: Text) => Net.errorOf (Host.Wire.Items [Host.Wire.Words code, Host.Wire.Words "why"])
  match (answer "Stale", answer "TooSlow", answer "Other", answer "Unheard", Net.errorOf (Host.Wire.Number 3)) with
    | (Net.Error.Stale, Net.Error.TooSlow, Net.Error.Other "why", Net.Error.Other "why", Net.Error.Other _) => True
    | _ => False

test "Net.real under IO.simulate can't listen" := !(IO.simulate [] (() => Net.real (() => (Net.echoService 0) ()))).snd

test "Net.real under IO.simulate can't send, even to a socket it made up" :=
  match (IO.simulate [] (() =>
    Net.real (() => Net.send (Socket.fromNumber 7, ["x".utf8], Duration.ofSeconds 1)))).snd with
    | Err (Net.Error.Other _) => True
    | _ => False

test "Net.scriptedWith: listen can fail" :=
  !(Net.scriptedWith { listen = Some Net.Error.PortInUse, accept = [], send = None } [] (Net.echoService 8080)).fst

test "Net.scriptedWith: accept fails first, then the callers connect" :=
  (Net.scriptedWith { listen = None, accept = [Net.Error.TooMany], send = None } [[Net.Step.Says "x".utf8]] (() =>
    match (
      Net.accept (Listener.fromNumber 0),
      Net.accept (Listener.fromNumber 0),
      Net.accept (Listener.fromNumber 0)
    ) with
      | (Err Net.Error.TooMany, Ok _, Err Net.Error.Stopping) => True
      | _ => False)).fst

test "Net.scriptedWith: a send that fails gives the caller nothing, and the echo closes it" :=
  let callers :=
    (Net.scriptedWith
      { listen = None, accept = [], send = Some Net.Error.TooSlow }
      [[Net.Step.Says "x".utf8]]
      (Net.echoService 8080)).snd
  callers.map (.heard) == [""] ∧ callers.map (.open) == [False]

test "Net.scripted: after finishSending the caller is open and can be read to its end, but not sent to" :=
  let (answers, callers) :=
    Net.scripted [[Net.Step.Says "request".utf8, Net.Step.Says " and more".utf8, Net.Step.HangsUp]] (() =>
      match Net.accept (Listener.fromNumber 0) with
        | Err _ => []
        | Ok socket =>
          let limit := Duration.ofSeconds 1
          let first := Net.receive (socket, limit)
          let sent := Net.send (socket, ["answer".utf8], limit)
          Net.finishSending socket
          Net.finishSending socket
          let late := Net.send (socket, ["too late".utf8], limit)
          let rest := [Net.receive (socket, limit), Net.receive (socket, limit)]
          [
            first == Ok (Net.Received.Arrived "request".utf8),
            sent == Ok (),
            late == Err Net.Error.PeerGone,
            rest == [Ok (Net.Received.Arrived " and more".utf8), Ok Net.Received.Closed]
          ])
  answers == [True, True, True, True]
    ∧ callers.map (.heard) == ["answer"]
    ∧ callers.map (.finishedSending) == [True]
    ∧ callers.map (.open) == [True]

test "Net.Step.inPieces: a caller who says it two bytes at a time is heard whole" :=
  let steps := Net.Step.inPieces 2 "hello".utf8
  let callers := (Net.scripted [steps ++ [Net.Step.HangsUp]] (Net.echoService 8080)).snd
  steps.length == 3
    ∧ (Net.Step.inPieces 0 "abc".utf8).length == 3
    ∧ (Net.Step.inPieces 5 Bytes.empty).length == 0
    ∧ callers.map (.heard) == ["hello"]
    ∧ callers.map (.got.length) == [3]

--| How many bytes each of two receives from the first caller gave.
def Net.twoReceives (): {Net} List Nat := match Net.accept (Listener.fromNumber 0) with
  | Err _ => []
  | Ok socket =>
    let size := (answer: Result Net.Received Net.Error) =>
      match answer with
        | Ok (Net.Received.Arrived bytes) => bytes.length
        | _ => 0
    [size (Net.receive (socket, Duration.ofSeconds 1)), size (Net.receive (socket, Duration.ofSeconds 1))]

test "Net.scripted: one receive gives at most 64 KiB, and the rest comes at the next" :=
  let big := Bytes.fromNats (List.replicate 70000 7)
  (Net.scripted [[Net.Step.Says big]] Net.twoReceives).fst == [65536, 4464]

test "Net.scripted: a caller who says no bytes has said nothing" :=
  (Net.scripted [[Net.Step.Says Bytes.empty, Net.Step.Says "x".utf8, Net.Step.Says Bytes.empty]] Net.twoReceives).fst
    == [1, 0]

--| Receives once from the next caller and closes it.
def Net.receiveAndClose (): {Net} () := match Net.accept (Listener.fromNumber 0) with
  | Err _ => ()
  | Ok socket =>
    let _ := Net.receive (socket, Duration.ofSeconds 1)
    Net.close socket

test "Net.scripted: closing a caller who has more to say is a reset; one who has said it all, or hung up, isn't" :=
  let callers :=
    (Net.scripted
      [
        [Net.Step.Says "request".utf8, Net.Step.Says " and more".utf8],
        [Net.Step.Says "request".utf8, Net.Step.HangsUp],
        [Net.Step.Says "request".utf8],
        [Net.Step.Says "request".utf8, Net.Step.Waits (Duration.ofSeconds 3600), Net.Step.Says "the next".utf8]
      ]
      (() =>
        Net.receiveAndClose ()
        Net.receiveAndClose ()
        Net.receiveAndClose ()
        Net.receiveAndClose ())).snd
  callers.map (.reset) == [True, False, False, False]

--| What two sends of "abcdef" to the next caller answered, each watching or
--| not, a receive between them, and the milliseconds it all took.
def Net.sendTwice (watching: Bool) (): {Net, Clock} List Text := match Net.accept (Listener.fromNumber 0) with
  | Err _ => []
  | Ok socket =>
    let limit := Duration.ofSeconds 2
    let send := () =>
      if watching then "${Net.sendWatching (socket, ["abc".utf8, "def".utf8], limit)}"
      else "${Net.send (socket, ["abc".utf8, "def".utf8], limit)}"
    let first := send ()
    let between := match Net.receive (socket, Duration.ofMicros 0) with
      | Ok (Net.Received.Arrived bytes) => bytes.toTextLossy
      | other => "${other}"
    let second := send ()
    [first, between, second, "${(Clock.elapsed ()).toMillis}"]

test "Net.scriptedTimed: a caller with room for some bytes takes those; a send waits, and one that watches stops at what it hears" :=
  let ran := (watching: Bool) (room: Option Nat) (steps: List Net.Step) =>
    let (said, callers) := Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.scriptedTimed { Net.Faults.none | room } [steps] (Net.sendTwice watching))
    (said, callers.map (.heard))
  let late := [Net.Step.Waits (Duration.ofMillis 500), Net.Step.Says "no".utf8]
  [
    ran True None late,
    ran True (Some 4) late,
    ran True (Some 4) [Net.Step.Says "no".utf8, Net.Step.HangsUp],
    ran True (Some 4) [Net.Step.Waits (Duration.ofMillis 500), Net.Step.Resets],
    ran False (Some 4) late
  ]
    == [
      (["Ok Whole", "Ok TimedOut", "Ok Whole", "0"], ["abcdefabcdef"]),
      (["Ok (Part 4)", "no", "Err TooSlow", "2500"], ["abcd"]),
      (["Ok (Part 4)", "no", "Ok (Part 0)", "0"], ["abcd"]),
      (["Err PeerGone", "Err PeerGone", "Err PeerGone", "500"], ["abcd"]),
      (["Err TooSlow", "Ok TimedOut", "Err TooSlow", "4000"], ["abcd"])
    ]

test "Net.scripted: a send to a caller who has reset is PeerGone, and to one who has hung up is sent" :=
  (Net.scripted [[Net.Step.Resets], [Net.Step.HangsUp]] (() =>
    match (Net.accept (Listener.fromNumber 0), Net.accept (Listener.fromNumber 0)) with
      | (Ok gone, Ok quiet) =>
        (Net.send (gone, ["x".utf8], Duration.ofSeconds 1), Net.send (quiet, ["x".utf8], Duration.ofSeconds 1))
          == (Err Net.Error.PeerGone, Ok ())
      | _ => False)).fst

test "Net.scripted: port 0 gets a port, a port twice is PortInUse, and stopping gives it back" :=
  (Net.scripted [] (() =>
    let port := (answer: Result Net.Listening Net.Error) =>
      match answer with
        | Ok listening => listening.port
        | Err Net.Error.PortInUse => 1
        | Err _ => 2
    let first := Net.listen (Net.Interface.Loopback, 0)
    let second := Net.listen (Net.Interface.Loopback, 8080)
    let third := Net.listen (Net.Interface.Everywhere, 8080)
    match second with
      | Err _ => []
      | Ok listening =>
        Net.stopListening listening.listener
        [
          port first,
          port second,
          port third,
          port (Net.listen (Net.Interface.Loopback, 8080)),
          port (Net.listen (Net.Interface.Loopback, 49153)),
          port (Net.listen (Net.Interface.Loopback, 0)),
          port (Net.listen (Net.Interface.Loopback, 65536))
        ])).fst
    == [49152, 8080, 1, 8080, 49153, 49154, 2]

--| Counts the bytes `socket`'s caller says before `deadline` on the
--| elapsed clock, trying again after each receive, for at most `turns`
--| receives: the loop a server keeps a limit on a whole request with.
def Net.hearUntil (socket: Socket) (deadline: Duration) (heard: Nat): (turns: Nat) → {Net, Clock} Nat
  | 0 => heard
  | Succ turns =>
    let now := (Clock.elapsed ()).toMicros
    if now >= deadline.toMicros then heard
    else
      match Net.receive (socket, Duration.ofMicros (deadline.toMicros - now)) with
        | Ok (Net.Received.Arrived bytes) => Net.hearUntil socket deadline (heard + bytes.length) turns
        | Ok Net.Received.TimedOut => Net.hearUntil socket deadline heard turns
        | _ => heard

--| What [`Net.hearUntil`] heard of the first caller in three seconds, and
--| what the clock read afterwards.
def Net.threeSeconds (): {Net, Clock} (Nat, Duration) := match Net.accept (Listener.fromNumber 0) with
  | Err _ => (0, Clock.elapsed ())
  | Ok socket =>
    let heard := Net.hearUntil socket (Duration.ofSeconds 3) (heard := 0) (turns := 100)
    (heard, Clock.elapsed ())

test "Net.scriptedTimed: a caller who says a byte every two seconds is cut off at the three-second limit" :=
  let drip := [
    Net.Step.Says "a".utf8,
    Net.Step.Waits (Duration.ofSeconds 2),
    Net.Step.Says "b".utf8,
    Net.Step.Waits (Duration.ofSeconds 2),
    Net.Step.Says "c".utf8
  ]
  (Clock.fixed (Instant.ofSeconds 0) (() => Net.scriptedTimed Net.Faults.none [drip] Net.threeSeconds)).fst
    == (2, Duration.ofSeconds 3)

test "Net.scriptedTimed: a silent caller costs the limit and no more" :=
  (Clock.fixed (Instant.ofSeconds 0) (() => Net.scriptedTimed Net.Faults.none [[]] Net.threeSeconds)).fst
    == (0, Duration.ofSeconds 3)

test "Net.scripted: with no clock a wait longer than the limit times out, and a shorter one is waited out" :=
  (Net.scripted [[Net.Step.Waits (Duration.ofMillis 1500), Net.Step.Says "late".utf8]] Net.twoReceives).fst == [0, 4]

test "Net.scriptedWith: asked to stop while serving the second caller, the third never connects" :=
  let (served, callers) :=
    Net.scriptedWith
      { listen = None, accept = [], send = None, stopAfter = Some 2 }
      [[Net.Step.Says "a".utf8, Net.Step.HangsUp], [Net.Step.Says "b".utf8, Net.Step.HangsUp], [Net.Step.Says "c".utf8]]
      (Net.echoService 8080)
  served ∧ callers.map (.heard) == ["a", "b"] ∧ callers.map (.open) == [False, False]

test "Net.scripted: accept on a listener that has been stopped is Stale, though a caller waits" :=
  (Net.scripted [[Net.Step.Says "x".utf8]] (() =>
    match Net.listen (Net.Interface.Loopback, 8080) with
      | Err _ => False
      | Ok listening =>
        Net.stopListening listening.listener
        match Net.accept listening.listener with
          | Err Net.Error.Stale => True
          | _ => False)).fst

test "Net.askedToStop: false until the caller of stopAfter connects, and under IO.simulate" :=
  let asked :=
    (Net.scriptedWith
      { listen = None, accept = [], send = None, stopAfter = Some 2 }
      [[Net.Step.HangsUp], [Net.Step.HangsUp], [Net.Step.HangsUp]]
      (() =>
        let before := Net.askedToStop ()
        let _ := Net.accept (Listener.fromNumber 0)
        let during := Net.askedToStop ()
        let _ := Net.accept (Listener.fromNumber 0)
        [before, during, Net.askedToStop ()])).fst
  asked == [False, False, True]
    ∧ (Net.scripted [[]] (() => Net.askedToStop ())).fst == False
    ∧ (IO.simulate [] (() => Net.real (() => Net.askedToStop ()))).snd == False
test "Net.scriptedTimed: stopAt asks once the clock is there, in the middle of a caller, and accept then answers Stopping" :=
  let faults: Net.Faults := { listen = None, accept = [], send = None, stopAt = Some (Duration.ofMillis 700) }
  let asked :=
    (Clock.fixed (Instant.ofSeconds 0) (() =>
      Net.scriptedTimed faults [[], [Net.Step.HangsUp]] (() =>
        match Net.accept (Listener.fromNumber 0) with
          | Err _ => []
          | Ok socket =>
            let before := Net.askedToStop ()
            let _ := Net.receive (socket, Duration.ofMillis 500)
            let during := Net.askedToStop ()
            let _ := Net.receive (socket, Duration.ofMillis 500)
            let after := Net.askedToStop ()
            let stopping := match Net.accept (Listener.fromNumber 0) with
              | Err Net.Error.Stopping => True
              | _ => False
            [before, during, after, stopping]))).fst
  asked == [False, False, True, True] ∧ (Net.scriptedWith faults [[]] (() => Net.askedToStop ())).fst == False
test "Net.scriptedTimed: a send made TooSlow takes its limit on the clock" :=
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed { listen = None, accept = [], send = Some Net.Error.TooSlow } [[]] (() =>
      match Net.accept (Listener.fromNumber 0) with
        | Err _ => 0
        | Ok socket =>
          let _ := Net.send (socket, ["a".utf8], Duration.ofMillis 1500)
          (Clock.elapsed ()).toMillis))).fst
    == 1500

--| Under `faults`, with a caller who is silent: what a `send` of twenty
--| bytes answers that begins once `quiet` milliseconds have been spent on a
--| `receive`, with a limit of thirty seconds, and the milliseconds gone by then.
def Net.Tests.sendAfter (quiet: Nat) (faults: Net.Faults): (Option Net.Error, Nat) :=
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed faults [[]] (() =>
      match Net.accept (Listener.fromNumber 0) with
        | Err error => (Some error, 0)
        | Ok socket =>
          let _ := Net.receive (socket, Duration.ofMillis quiet)
          let answer :=
            Net.send (socket, ["twenty bytes of it!!".utf8], Duration.ofSeconds 30)
              |> match some
                | Err error => error
          (answer, (Clock.elapsed ()).toMillis)))).fst

test "Net.scriptedTimed: once asked to stop, a send waits no longer than stopWithin after the asking" :=
  let faults: Net.Faults :=
    { listen = None, accept = [], send = None, room = Some 10, stopAt = Some (Duration.ofSeconds 2) }
  let stopping := { faults | stopWithin = Some (Duration.ofSeconds 8) }
  let slow := Some Net.Error.TooSlow
  -- Without `stopWithin`, begun after the asking, under way at it, and begun when no time is left.
  Net.Tests.sendAfter 5000 faults == (slow, 35000)
    ∧ [5000, 1000, 11000].map (quiet => Net.Tests.sendAfter quiet stopping)
      == [(slow, 10000), (slow, 10000), (slow, 11000)]
    ∧ Net.Tests.sendAfter 5000 { stopping | room = None, send = slow } == (slow, 10000)
    ∧ Net.Tests.sendAfter 11000 { stopping | room = None } == (None, 11000)
    ∧ Net.Tests.sendAfter 5000 { stopping | stopAt = Some (Duration.ofSeconds 40) } == (slow, 35000)

test "Net.scriptedTimed: with stopAfter the asking is when that caller connects" :=
  let faults: Net.Faults := {
    listen = None,
    accept = [],
    send = None,
    room = Some 10,
    stopAfter = Some 1,
    stopWithin = Some (Duration.ofSeconds 8)
  }
  Net.Tests.sendAfter 5000 faults == (Some Net.Error.TooSlow, 8000)
    ∧ Net.Tests.sendAfter 5000 { faults | stopAfter = Some 2 } == (Some Net.Error.TooSlow, 35000)

-- A client of a protocol of lines, for the tests of `Net.expecting`.

--| Receives until what has come ends in a newline, for at most `turns`
--| receives: the line without it, or `None` if the peer closed or was silent.
def Net.hearLine (socket: Socket) (sofar: Bytes): (turns: Nat) → {Net} Option Text
  | 0 => None
  | Succ turns =>
    let Ok (Net.Received.Arrived bytes) := Net.receive (socket, Duration.ofSeconds 1) else None
    let all := sofar.append bytes
    match all.toTextLossy.stripSuffix "\n" with
      | Some line => Some line
      | None => Net.hearLine socket all turns

--| Sends each line, `size` bytes at a write, and hears the answer to it.
def Net.askLines (size: Nat) (lines: List Text) (): {Net} List (Option Text) :=
  match Net.accept (Listener.fromNumber 0) with
    | Err _ => []
    | Ok socket =>
      let replies := lines.map (line =>
        let pieces := "${line}\n".utf8.toList.chunksOf size |> .map Bytes.fromList
        let _ := pieces.map (piece => Net.send (socket, [piece], Duration.ofSeconds 1))
        Net.hearLine socket Bytes.empty 100)
      Net.close socket
      replies

def Net.greetings: List (List Net.Exchange) :=
  [[Net.Exchange.text "HELLO\n" "HI\n", { hears = "BYE\n".utf8, does = Net.Step.inPieces 1 "SEE YOU\n".utf8 }]]

test "Net.expecting: a client that keeps to the script, however its writes and the answers are cut" :=
  [1, 2, 100].all (size =>
    Net.expecting Net.greetings (Net.askLines size ["HELLO", "BYE"]) == ([Some "HI", Some "SEE YOU"], []))

test "Net.expecting: a wrong line is hung up on, and both sides are shown" :=
  Net.expecting Net.greetings (Net.askLines 100 ["HELLO", "BEY"])
    == ([Some "HI", None], [{ connection = 1, exchange = 2, expected = "BYE\n".utf8, heard = "BEY\n".utf8 }])

test "Net.expecting: a client that stops short, says too much, or never connects" :=
  (Net.expecting Net.greetings (Net.askLines 100 ["HELLO"])).snd
    == [{ connection = 1, exchange = 2, expected = "BYE\n".utf8, heard = Bytes.empty }]
    ∧ (Net.expecting Net.greetings (Net.askLines 100 ["HELLO", "BYE", "MORE"]))
      == (
        [Some "HI", Some "SEE YOU", None],
        [{ connection = 1, exchange = 3, expected = Bytes.empty, heard = "MORE\n".utf8 }]
      )
    ∧ (Net.expecting Net.greetings (() => ())).snd
      == [{ connection = 1, exchange = 1, expected = "HELLO\n".utf8, heard = Bytes.empty }]

test "Net.expecting: a client that waits for a peer with nothing to say times out" :=
  Net.expecting [[]] (() =>
    match Net.accept (Listener.fromNumber 0) with
      | Err _ => False
      | Ok socket => Net.receive (socket, Duration.ofSeconds 1) == Ok Net.Received.TimedOut)
    == (True, [])

test "Net.answering: a peer speaks first, when its exchange hears nothing" :=
  Net.expecting [[{ hears = Bytes.empty, does = [Net.Step.Says "READY\n".utf8] }]] (() =>
    match Net.accept (Listener.fromNumber 0) with
      | Err _ => None
      | Ok socket => Net.hearLine socket Bytes.empty 10)
    == (Some "READY", [])

-- A client that connects, for the tests of `connect`.

--| Connects to the database, sends `question` and hears a line back.
def Net.askDatabase (question: Text) (): {Net} Result (Option Text) Net.Error :=
  match Net.connect ({ host = "db.internal", port = 5432 }, Duration.ofSeconds 5) with
    | Err error => Err error
    | Ok socket =>
      let _ := Net.send (socket, [question.utf8], Duration.ofSeconds 1)
      let answer := Net.hearLine socket Bytes.empty 10
      Net.close socket
      Ok answer

--| Why a `connect` failed, or `None` if it didn't.
def Net.whyNot: (answer: Result Socket Net.Error) → Option Net.Error
  | Ok _ => None
  | Err error => Some error

test "Net.connect: under Net.expecting a client connects, asks and is answered, and where it connected is kept" :=
  Net.expecting [[Net.Exchange.text "PING\n" "PONG\n"]] (Net.askDatabase "PING\n") == (Ok (Some "PONG"), [])
    ∧ ((Net.answering [Net.Exchange.peer []] (Net.askDatabase "")).snd.map (.connectedTo))
      == [Some { host = "db.internal", port = 5432 }]
    ∧ ((Net.scripted [[]] (() => Net.accept (Listener.fromNumber 0))).snd.map (.connectedTo)) == [None]

test "Net.connect: with no peer left it is refused, and a limit of zero is timed out" :=
  (Net.scripted [] (Net.askDatabase "PING\n")).fst == Err Net.Error.Refused
    ∧ (Net.scripted [[]] (() =>
      Net.whyNot (Net.connect ({ host = "db.internal", port = 5432 }, Duration.ofSeconds 0)))).fst
      == Some Net.Error.TimedOut

test "Net.connect: a peer that hangs up early, and one that is silent" :=
  (Net.scripted [[Net.Step.HangsUp]] (Net.askDatabase "PING\n")).fst == Ok None
    ∧ (Net.answering [(heard: Bytes) => []] (Net.askDatabase "PING\n")).fst == Ok None

test "Net.scriptedWith: the first connects fail as told, then a peer is reached" :=
  let faults: Net.Faults :=
    { listen = None, accept = [], send = None, connect = [Net.Error.NoSuchName, Net.Error.Refused, Net.Error.TimedOut] }
  (Net.scriptedWith faults [[Net.Step.Says "READY\n".utf8]] (() =>
    let to: Net.Address := { host = "db.internal", port = 5432 }
    let tries := [1, 2, 3].map (_ => Net.whyNot (Net.connect (to, Duration.ofSeconds 5)))
    match Net.connect (to, Duration.ofSeconds 5) with
      | Err _ => (tries, None)
      | Ok socket => (tries, Net.hearLine socket Bytes.empty 10))).fst
    == ([Some Net.Error.NoSuchName, Some Net.Error.Refused, Some Net.Error.TimedOut], Some "READY")

test "Net.scriptedTimed: a connect that times out takes its limit on the clock, and no other failure takes any" :=
  let faults: Net.Faults :=
    { listen = None, accept = [], send = None, connect = [Net.Error.Refused, Net.Error.TimedOut] }
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed faults [] (() =>
      let to: Net.Address := { host = "db.internal", port = 5432 }
      let refused := Net.whyNot (Net.connect (to, Duration.ofSeconds 5))
      let before := (Clock.elapsed ()).toMillis
      let slow := Net.whyNot (Net.connect (to, Duration.ofSeconds 5))
      (refused, before, slow, (Clock.elapsed ()).toMillis)))).fst
    == (Some Net.Error.Refused, 0, Some Net.Error.TimedOut, 5000)

test "Net.scriptedTimed: once asked to stop, a connect waits no longer than stopWithin after the asking" :=
  let faults: Net.Faults := {
    listen = None,
    accept = [],
    send = None,
    connect = [Net.Error.TimedOut],
    stopAt = Some (Duration.ofSeconds 2),
    stopWithin = Some (Duration.ofSeconds 8)
  }
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed faults [[]] (() =>
      let to: Net.Address := { host = "db.internal", port = 5432 }
      let slow := Net.whyNot (Net.connect (to, Duration.ofSeconds 30))
      let gone := (Clock.elapsed ()).toMillis
      -- The peer is there to be reached, but no time is left to reach it.
      let late := Net.whyNot (Net.connect (to, Duration.ofSeconds 30))
      (slow, gone, late, (Clock.elapsed ()).toMillis))))
    == ((Some Net.Error.TimedOut, 10000, Some Net.Error.TimedOut, 10000), [])

test "Net.scriptedTimed: with stopAfter 0 the program has been asked to stop from the start" :=
  let faults: Net.Faults := {
    listen = None,
    accept = [],
    send = None,
    connect = [Net.Error.TimedOut],
    stopAfter = Some 0,
    stopWithin = Some (Duration.ofSeconds 8)
  }
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.scriptedTimed faults [] (() =>
      let _ := Net.connect ({ host = "db.internal", port = 5432 }, Duration.ofSeconds 30)
      (Clock.elapsed ()).toMillis))).fst
    == 8000

test "Socket: == is the same connection, closed or not, and not another to the same place" :=
  let home: Net.Address := { host = "db.internal", port = 5432 }
  let ran := Net.scripted [[], []] (() =>
    match Net.connect (home, Duration.ofSeconds 1), Net.connect (home, Duration.ofSeconds 1) with
      | Ok first, Ok second =>
        Net.close first
        [first == first, first == second, Ok first == (Err Net.Error.Refused: Result Socket Net.Error)]
      | _, _ => [])
  ran.fst == [True, False, False]

test "Net.real under IO.simulate can't connect" :=
  match (IO.simulate [] (() =>
    Net.real (() => Net.connect ({ host = "127.0.0.1", port = 5432 }, Duration.ofSeconds 1)))).snd with
    | Err (Net.Error.Other _) => True
    | _ => False

test "Net.connect: a port over 65535 is no port, whatever the limit, as on the real network, and reaches no peer" :=
  let far: Net.Address := { host = "db.internal", port = 65536 }
  let tried := Net.scripted [[]] (() =>
    [Net.whyNot (Net.connect (far, Duration.ofSeconds 5)), Net.whyNot (Net.connect (far, Duration.ofSeconds 0))])
  let why := Some (Net.Error.Other "65536 is not a port: the largest is 65535")
  tried.fst == [why, why] ∧ tried.snd.length == 0

test "Net.listenOnly: a connect is refused in words, and nothing is asked of the host" :=
  let tried := IO.simulate [] (() =>
    Net.listenOnly (() => Net.whyNot (Net.connect ({ host = "127.0.0.1", port = 5432 }, Duration.ofSeconds 1))))
  tried.snd == Some (Net.Error.Other Net.listenOnlyRefusal)

--| [`Net.listenOnly`] round a caller's program, as a server has it round
--| its routes.
def Net.serving (route: () → {IO | e} a): {IO | e} a := Net.listenOnly (() =>
  let _ := Net.accept (Listener.fromNumber 0)
  route ())

test "Net.listenOnly: a connect of the caller's own, inside it, is made on the network further out" :=
  let tried := IO.simulate [] (() =>
    Net.expecting [[Net.Exchange.text "PING\n" "PONG\n"]] (() => Net.serving (Net.askDatabase "PING\n")))
  tried.snd == (Ok (Some "PONG"), [])

test "Net.errorOf: connect's codes" :=
  let answer := (code: Text) => Net.errorOf (Host.Wire.Items [Host.Wire.Words code, Host.Wire.Words "why"])
  [answer "NoSuchName", answer "Refused", answer "TimedOut"]
    == [Net.Error.NoSuchName, Net.Error.Refused, Net.Error.TimedOut]

test "Net.answeringTimed: a peer's wait is on the clock, past a shorter limit" :=
  let slow := (heard: Bytes) => [Net.Step.Waits (Duration.ofSeconds 2), Net.Step.Says "x".utf8]
  (Clock.fixed (Instant.ofSeconds 0) (() =>
    Net.answeringTimed Net.Faults.none [slow] (() =>
      match Net.accept (Listener.fromNumber 0) with
        | Err _ => []
        | Ok socket =>
          let first := Net.receive (socket, Duration.ofSeconds 1)
          let second := Net.receive (socket, Duration.ofSeconds 5)
          [
            first == Ok Net.Received.TimedOut,
            second == Ok (Net.Received.Arrived "x".utf8),
            (Clock.elapsed ()).toMillis == 2000
          ]))).fst
    == [True, True, True]
