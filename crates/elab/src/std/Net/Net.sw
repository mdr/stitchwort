--| `Net`: listening for connections and talking over them, as an ability.
--| A serving loop says `{Net}` in its row; `main` puts the real network on
--| with [`Net.real`], and a test puts on callers it scripts,
--| [`Net.scripted`], so the loop is tested with no socket and no waiting.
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
--| a time. `receive` answers with what has arrived, at most 64 KiB, and
--| never waits for a whole message: a reader puts the pieces together.
--|
--| **Handles.** A [`Listener`] and a [`Socket`] are made only by `listen`
--| and `accept`. One that is closed, or was never open, is `Stale` in every
--| operation and never reaches another connection. Whatever a program
--| leaves open is closed when it ends.
--|
--| **Limits.** A program may hold 1,024 listeners and sockets open at once;
--| the next `listen` or `accept` answers `TooMany` until one is closed. One
--| `receive` gives at most 64 KiB (65,536 bytes). A time limit longer than
--| a day is a day.
--|
--| **Runners.** `stitchwort run`, `--native` and a built executable have
--| sockets, on Unix. Under `--js` and in the playground a program that
--| reaches `Net.real`'s first operation stops with "this runner can't
--| perform `net.listen`".
-- docs/proposals/net.md. The host side is crates/rt/src/host/net.rs.

--| An open connection: what `accept` gives, and `receive`, `send` and
--| `close` take.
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

--| What a `receive` found.
type Net.Received =
  | Arrived (bytes: Bytes) -- what has come so far: at least one byte, at most 64 KiB
  | Closed -- the caller hung up, in order; nothing more will come
  | TimedOut -- nothing came in the time allowed

--| Why an operation of `Net` failed.
type Net.Error =
  | PortInUse -- `listen`: another program has the port
  | NotAllowed -- `listen`: the port needs a right the program lacks (under 1024, usually)
  | Stopping -- `accept`: the program has been asked to stop; under `Net.scripted`, no caller is left
  | PeerGone -- `receive`, `send`: the connection was reset, or written to after the caller left
  | TooSlow -- `send`: the caller didn't take the bytes in time; some may have gone
  | Stale -- the handle is closed, was never open, or is the other kind
  | TooMany -- `listen`, `accept`: 1,024 handles are open, or the system refused another
  | Other (why: Text) -- anything else, in the system's words, for a log

--| Listening for callers and talking to them.
ability Net where
  listen: (Net.Interface, Nat) → {Net} Result Net.Listening Net.Error -- starts listening on a port; port 0 lets the system pick, and the answer says which
  accept: Listener → {Net} Result Socket Net.Error -- waits for the next caller
  receive: (Socket, Duration) → {Net} Result Net.Received Net.Error -- what has arrived, waiting at most that long for the first of it
  send: (Socket, List Bytes, Duration) → {Net} Result () Net.Error -- sends every piece, in order, within that long; after an error the socket is only good for `close`
  finishSending: Socket → {Net} () -- says we will send no more, so the caller sees the end of the answer, while it can still be received from; a `send` afterwards is `PeerGone`; on a stale socket, or a second time, nothing
  close: Socket → {Net} () -- hangs up, at once; on a socket already closed, nothing
  stopListening: Listener → {Net} () -- gives the port back; on a listener already stopped, nothing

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

--| `net.accept`'s answer, `Number handle`.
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

--| `net.send`'s answer, `Absent`.
def Net.sent: (answer: Host.Wire) → Result () Net.Error
  | Host.Wire.Absent => Ok ()
  | answer => Err (Net.errorOf answer)

--| Runs `prog` on the machine's network. Every listener and socket it
--| leaves open is closed when the program ends, however it ends. Where
--| there is no network (under `--js`, in the playground) the first
--| operation stops the run; under [`IO.simulate`] `listen` answers
--| `Err (Other …)`, so nothing is ever open.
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
    | Net.receive ask, resume =>
      let argument := Host.Wire.Items [Net.number ask.fst.toNumber, Net.limit ask.snd]
      resume (Net.received (IO.host ("net.receive", argument)))
    | Net.send ask, resume =>
      let (socket, pieces, limit) := ask
      let argument :=
        Host.Wire.Items [Net.number socket.toNumber, Host.Wire.Items (pieces.map Host.Wire.Bytes), Net.limit limit]
      resume (Net.sent (IO.host ("net.send", argument)))
    | Net.finishSending socket, resume =>
      let _ := IO.host ("net.finish", Net.number socket.toNumber)
      resume ()
    | Net.close socket, resume =>
      let _ := IO.host ("net.close", Net.number socket.toNumber)
      resume ()
    | Net.stopListening listener, resume =>
      let _ := IO.host ("net.close", Net.number listener.toNumber)
      resume ()

--| Asks for a clean stop. As it is, a signal that ends a program (SIGTERM,
--| which `docker stop` and `kill` send, or SIGINT, Ctrl-C) ends it at
--| once, whatever it was doing. After this the first one asks instead:
--| every `accept` from then on answers `Err Stopping`, at once if it was
--| waiting, and a `Clock.pause` ends early. A serving loop that leaves on
--| `Stopping` so finishes the caller it has, takes no other, and returns;
--| `main` returns, what was printed is written out, and the program's
--| status is its own (0). `receive` and `send` aren't interrupted: their
--| time limits are theirs.
--|
--| The program has `within` to do that, at most a day. If it is still
--| running then, or a second signal comes, it is ended as a signal always
--| ended it (a shell sees 143 for SIGTERM).
--|
--| [`Http.serve`] calls this. Under [`IO.simulate`] it does nothing; where
--| there are no sockets (`--js`, the playground) it stops the run with
--| "this runner can't perform `stop.heed`".
def Net.stopCleanly (within: Duration): {IO} () :=
  let _ := IO.host ("stop.heed", Net.limit within)
  ()

-- Scripted callers

--| What a scripted caller does next, each time the program receives from
--| it. A caller with no step left says nothing: the receive times out.
type Net.Step =
  | Says (bytes: Bytes) -- these bytes arrive
  | HangsUp -- the caller has hung up: `Closed`, from now on
  | Resets -- the connection is reset: `PeerGone`, from now on

--| A scripted caller as the test finds it afterwards: the steps it never
--| got to, what the program sent it, whether the program said it had
--| finished sending ([`Net.finishSending`]), and whether it left the caller open.
type Net.Caller = {
  left: List Net.Step,
  got: List Bytes,
  finishedSending: Bool,
  open: Bool
}

--| Failures for [`Net.scriptedWith`] to answer with, where
--| [`Net.scripted`] always succeeds.
type Net.Faults = {
  listen: Option Net.Error, -- every `listen` answers this error
  accept: List Net.Error, -- the first `accept`s answer these, one each, before any caller connects
  send: Option Net.Error, -- every `send` answers this error, and the caller gets nothing
  stopAfter: Option Nat := None -- the program is asked to stop while it serves this caller (counting from 1): later callers never connect, and the next `accept` answers `Stopping`
}

--| No failures: what [`Net.scripted`] runs with.
def Net.Faults.none: Net.Faults := { listen = None, accept = [], send = None }

--| The callers who connect before the program is asked to stop.
def Net.Faults.intime (faults: Net.Faults) (callers: List (List Net.Step)): List (List Net.Step) :=
  match faults.stopAfter with
    | Some count => callers.take count
    | None => callers

--| Where [`Net.scripted`] is in its script: the failures `accept` has yet
--| to answer, the callers yet to connect, and those who have, in order, a
--| socket's number being its caller's place.
type Net.World = {
  refusals: List Net.Error,
  toCome: List (List Net.Step),
  callers: List Net.Caller
}

--| The world with `socket`'s caller changed by `to`.
def Net.World.change (world: Net.World) (socket: Socket) (to: Net.Caller → Net.Caller): Net.World := {
  refusals = world.refusals,
  toCome = world.toCome,
  callers = world.callers.withIndex.map (pair => if pair.fst == socket.toNumber then to pair.snd else pair.snd)
}

--| What a `receive` from `socket` answers, and the world after it.
def Net.World.receive (world: Net.World) (socket: Socket): (Result Net.Received Net.Error, Net.World) :=
  match List.get world.callers socket.toNumber with
    | None => (Err Net.Error.Stale, world)
    | Some caller =>
      if caller.open then
        match caller.left with
          | [] => (Ok Net.Received.TimedOut, world)
          | [Net.Step.Says bytes, ..rest] =>
            (Ok (Net.Received.Arrived bytes), world.change socket (c => { c | left = rest }))
          | [Net.Step.HangsUp, .._] => (Ok Net.Received.Closed, world)
          | [Net.Step.Resets, .._] => (Err Net.Error.PeerGone, world)
      else (Err Net.Error.Stale, world)

--| What a `send` of `pieces` to `socket` answers, and the world after it:
--| `PeerGone` once the program has finished sending.
def Net.World.send (world: Net.World) (socket: Socket) (pieces: List Bytes): (Result () Net.Error, Net.World) :=
  match List.get world.callers socket.toNumber with
    | None => (Err Net.Error.Stale, world)
    | Some caller =>
      if !caller.open then (Err Net.Error.Stale, world)
      else if caller.finishedSending then (Err Net.Error.PeerGone, world)
      else (Ok (), world.change socket (c => { c | got = c.got ++ pieces }))

--| [`Net.scripted`] with failures: `listen` and `send` answer the error
--| `faults` gives each, if it gives one, and the first `accept`s answer the
--| errors of `faults.accept`, one each, before the callers start to connect.
--| With `faults.stopAfter` the program is asked to stop while it serves
--| that caller: as on the real network, it finds out at its next `accept`,
--| which answers `Stopping`, and the callers after never connect.
def Net.scriptedWith (faults: Net.Faults) (callers: List (List Net.Step)) (prog: () → {Net | e} a):
    {e} (a, List Net.Caller) :=
  let run: Net.World → {e} (a, List Net.Caller) :=
    handle prog() with
      | return result => world => (result, world.callers)
      | Net.listen ask, resume => world =>
        match faults.listen with
          | Some error => resume (Err error) world
          | None => resume (Ok { listener = Listener.fromNumber 0, port = ask.snd }) world
      | Net.accept _, resume => world =>
        match world.refusals, world.toCome with
          | [error, ..later], _ =>
            resume (Err error) { refusals = later, toCome = world.toCome, callers = world.callers }
          | [], [] => resume (Err Net.Error.Stopping) world
          | [], [steps, ..rest] => resume (Ok (Socket.fromNumber world.callers.length)) {
            refusals = [],
            toCome = rest,
            callers = world.callers ++ [{ left = steps, got = [], finishedSending = False, open = True }]
          }
      | Net.receive ask, resume => world =>
        let answer := world.receive ask.fst
        resume answer.fst answer.snd
      | Net.send ask, resume => world =>
        let (socket, pieces, _) := ask
        match faults.send with
          | Some error => resume (Err error) world
          | None =>
            let answer := world.send socket pieces
            resume answer.fst answer.snd
      | Net.finishSending socket, resume => world =>
        resume () (world.change socket (c => if c.open then { c | finishedSending = True } else c))
      | Net.close socket, resume => world => resume () (world.change socket (c => { c | open = False }))
      | Net.stopListening _, resume => world => resume () world
  run { refusals = faults.accept, toCome = faults.intime callers, callers = [] }

--| Runs `prog` against scripted callers, and gives back with its result
--| what became of each caller who connected. The callers connect in order,
--| one at each `accept`; when none is left `accept` answers `Err Stopping`,
--| as it does when a service is asked to stop, so a serving loop ends. No
--| time passes: a time limit is met only by a caller with nothing left to
--| say. `listen` always succeeds, on the port asked for, `send` never
--| fails on an open socket ([`Net.scriptedWith`] makes them fail), and a
--| socket that has been closed is `Stale`. After `finishSending` the caller is
--| still open and its remaining steps can still be received; a `send` to
--| it is `PeerGone`.
def Net.scripted (callers: List (List Net.Step)) (prog: () → {Net | e} a): {e} (a, List Net.Caller) :=
  Net.scriptedWith Net.Faults.none callers prog

--| Everything the program sent a scripted caller, as text, with U+FFFD
--| where it isn't UTF-8: what a test compares.
def Net.Caller.heard (caller: Net.Caller): Text := (Bytes.concat caller.got).toTextLossy

-- An echo service, for the tests below: the loops take a number of turns
-- because a test calls them; a real server's loops are `Partial`.

--| Sends back whatever arrives from `socket`, for at most `turns` receives,
--| until the caller hangs up, is quiet for five seconds or is gone; then
--| closes the socket.
def Net.echo (socket: Socket): (turns: Nat) → {Net} ()
  | 0 => Net.close socket
  | Succ turns =>
    match Net.receive (socket, Duration.ofSeconds 5) with
      | Ok (Net.Received.Arrived bytes) =>
        match Net.send (socket, [bytes], Duration.ofSeconds 5) with
          | Ok _ => Net.echo socket turns
          | Err _ => Net.close socket
      | _ => Net.close socket

--| Echoes to one caller at a time, for at most `callers` of them, until
--| `accept` says to stop; then stops listening.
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
  callers.map (.heard) == ["a", "b"] ∧ callers.map (.left.length) == [1, 2]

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

test "Net.scriptedWith: asked to stop while serving the second caller, the third never connects" :=
  let (served, callers) :=
    Net.scriptedWith
      { listen = None, accept = [], send = None, stopAfter = Some 2 }
      [[Net.Step.Says "a".utf8, Net.Step.HangsUp], [Net.Step.Says "b".utf8, Net.Step.HangsUp], [Net.Step.Says "c".utf8]]
      (Net.echoService 8080)
  served ∧ callers.map (.heard) == ["a", "b"] ∧ callers.map (.open) == [False, False]
