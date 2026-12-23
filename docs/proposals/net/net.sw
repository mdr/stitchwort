-- `Net` as ../net.md proposes it: the ability, the scripted fake a test
-- uses, an echo server over it and tests. Today's language, on lane
-- SW-7669's `Bytes`; the real handler needs host operations that don't
-- exist yet. The loops take fuel only because this file's tests call them;
-- a real server's loop is `Partial`.
namespace Probe

import Std (Bytes, List, Nat, Option, Result, Text)

--| How long to wait. In std this belongs beside `Instant`.
type Duration = { millis: Nat }

--| An open connection. In std the number is hidden.
type Socket = { number: Nat }

--| A port being listened on.
type Listener = { number: Nat }

type Net.Interface = | Loopback | Everywhere

type Net.Listening = { listener: Listener, port: Nat }

type Net.Error =
  | PortInUse
  | NotAllowed
  | Stopping
  | PeerGone
  | TooSlow
  | Stale
  | TooMany
  | Other (why: Text)

type Net.Received = | Arrived (bytes: Bytes) | Closed | TimedOut

ability Net where
  listen: (Net.Interface, Nat) → {Net} Result Net.Listening Net.Error
  accept: Listener → {Net} Result Socket Net.Error
  receive: (Socket, Duration) → {Net} Result Net.Received Net.Error
  send: (Socket, List Bytes, Duration) → {Net} Result () Net.Error
  close: Socket → {Net} ()
  stopListening: Listener → {Net} ()

--| What a scripted caller does next, each time the program receives.
type Net.Step = | Says (bytes: Bytes) | HangsUp | Resets

--| A scripted caller as the test finds it afterwards: the steps it never
--| got to, what the program sent it, and whether the program closed it.
type Net.Caller = { left: List Net.Step, got: List Bytes, open: Bool }

type Net.World = { toCome: List (List Net.Step), callers: List Net.Caller }

def Net.World.change (world: Net.World) (socket: Socket) (to: Net.Caller → Net.Caller): Net.World := {
  toCome = world.toCome,
  callers = world.callers.withIndex.map (pair => if pair.fst == socket.number then to pair.snd else pair.snd)
}

--| A caller with nothing left to say is silent: the receive times out.
def Net.World.receive (world: Net.World) (socket: Socket): (Result Net.Received Net.Error, Net.World) :=
  match List.get world.callers socket.number with
    | None => (Err Net.Error.Stale, world)
    | Some caller =>
      if caller.open then
        match caller.left with
          | [] => (Ok Net.Received.TimedOut, world)
          | [Net.Step.Says bytes, ..rest] =>
            (Ok (Net.Received.Arrived bytes), world.change socket (c => { left = rest, got = c.got, open = True }))
          | [Net.Step.HangsUp, .._] => (Ok Net.Received.Closed, world)
          | [Net.Step.Resets, .._] => (Err Net.Error.PeerGone, world)
      else (Err Net.Error.Stale, world)

def Net.World.send (world: Net.World) (socket: Socket) (pieces: List Bytes): (Result () Net.Error, Net.World) :=
  match List.get world.callers socket.number with
    | None => (Err Net.Error.Stale, world)
    | Some caller =>
      if caller.open then (Ok (), world.change socket (c => { left = c.left, got = c.got ++ pieces, open = True }))
      else (Err Net.Error.Stale, world)

--| Runs `prog` against scripted callers, who connect in order, one after
--| the previous was accepted. When none is left, `accept` answers
--| `Err Stopping`, as it does when a service is asked to stop, so a serving
--| loop ends. No time passes: a time limit is met only by a silent caller.
def Net.scripted (callers: List (List Net.Step)) (prog: () → {Net | e} a): {e} (a, List Net.Caller) :=
  let run: Net.World → {e} (a, List Net.Caller) :=
    handle prog() with
      | return result => world => (result, world.callers)
      | Net.listen ask, resume => world => resume (Ok { listener = { number = 0 }, port = ask.snd }) world
      | Net.accept _, resume => world =>
        match world.toCome with
          | [] => resume (Err Net.Error.Stopping) world
          | [steps, ..rest] => resume (Ok { number = world.callers.length }) {
            toCome = rest,
            callers = world.callers ++ [{ left = steps, got = [], open = True }]
          }
      | Net.receive ask, resume => world =>
        let answer := world.receive ask.fst
        resume answer.fst answer.snd
      | Net.send ask, resume => world =>
        let (socket, pieces, _) := ask
        let answer := world.send socket pieces
        resume answer.fst answer.snd
      | Net.close socket, resume => world =>
        resume () (world.change socket (c => { left = c.left, got = c.got, open = False }))
      | Net.stopListening _, resume => world => resume () world
  run { toCome = callers, callers = [] }

--| Sends back whatever arrives until the caller hangs up, goes quiet for
--| five seconds or is gone; then closes.
def echo (socket: Socket): (fuel: Nat) → {Net} ()
  | 0 => Net.close socket
  | Succ fuel =>
    match Net.receive (socket, { millis = 5000 }) with
      | Ok (Net.Received.Arrived bytes) =>
        match Net.send (socket, [bytes], { millis = 5000 }) with
          | Ok _ => echo socket fuel
          | Err _ => Net.close socket
      | _ => Net.close socket

--| One caller at a time, until `accept` says to stop.
def serveEcho (listener: Listener): (fuel: Nat) → {Net} ()
  | 0 => Net.stopListening listener
  | Succ fuel =>
    match Net.accept listener with
      | Err _ => Net.stopListening listener
      | Ok socket =>
        echo socket 100
        serveEcho listener fuel

def echoService (): {Net} Bool := match Net.listen (Net.Interface.Loopback, 8080) with
  | Err _ => False
  | Ok listening =>
    serveEcho listening.listener 100
    True

def heard (caller: Net.Caller): Text := (Bytes.concat caller.got).toTextLossy

test "a caller who says two things and hangs up hears both, and is closed" :=
  let callers :=
    (Net.scripted [[Net.Step.Says "hello".utf8, Net.Step.Says " world".utf8, Net.Step.HangsUp]] echoService).snd
  callers.map heard == ["hello world"] ∧ callers.map (.open) == [False]

test "the peer sends these bytes, then goes silent: the time limit closes it" :=
  let callers := (Net.scripted [[Net.Step.Says "GET /".utf8]] echoService).snd
  callers.map heard == ["GET /"] ∧ callers.map (.open) == [False]

test "two callers, one after the other; the second is reset mid-way" :=
  let callers :=
    (Net.scripted
      [
        [Net.Step.Says "a".utf8, Net.Step.HangsUp],
        [Net.Step.Says "b".utf8, Net.Step.Resets, Net.Step.Says "never".utf8]
      ]
      echoService).snd
  callers.map heard == ["a", "b"] ∧ callers.map (.left.length) == [1, 2]

test "a socket used after it is closed is stale" :=
  (Net.scripted [[Net.Step.Says "x".utf8]] (() =>
    match Net.accept { number = 0 } with
      | Err _ => False
      | Ok socket =>
        Net.close socket
        match Net.receive (socket, { millis = 1 }) with
          | Err Net.Error.Stale => True
          | _ => False)).fst
