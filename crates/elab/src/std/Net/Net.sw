--| A stand-in, to be deleted when the real sockets arrive (SW-7709):
--| `Net`, `Duration` and the scripted callers as
--| docs/proposals/net/net.sw has them, with one more operation, `finish`, a `Net.real` that can't listen yet,
--| and `Timer`, which stands for the two operations `Clock` is to gain
--| (`Clock.elapsed` and `Clock.pause`). [`Http.serve`] is written against
--| these names.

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
  finish: Socket → {Net} () -- not in net.sw: nothing more will be sent; receiving still works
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
      | Net.finish _, resume => world => resume () world
      | Net.stopListening _, resume => world => resume () world
  run { toCome = callers, callers = [] }

--| Stand-in: the real `Net.real` performs the host's socket operations.
--| This one has no sockets, so `listen` answers that it can't.
def Net.real (prog: () → {Net, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Net.listen _, resume => resume (Err (Net.Error.Other "this build has no sockets yet (SW-7709)"))
    | Net.accept _, resume => resume (Err Net.Error.Stopping)
    | Net.receive _, resume => resume (Err Net.Error.Stale)
    | Net.send _, resume => resume (Err Net.Error.Stale)
    | Net.close _, resume => resume ()
    | Net.finish _, resume => resume ()
    | Net.stopListening _, resume => resume ()

--| Stand-in for what `Clock` is to gain: `elapsed`, how long the program
--| has run, by a clock that never goes back; and `pause`, which waits.
ability Timer where
  elapsed: () → {Timer} Duration
  pause: Duration → {Timer} ()

--| Stand-in: the time of day as the time run, and a pause that doesn't
--| wait. The real ones are host operations.
def Timer.real (prog: () → {Timer, IO | e} a): {IO | e} a := Clock.real (() =>
  handle prog() with
    | return result => result
    | Timer.elapsed _, resume => resume { millis = (Clock.now ()).toMillis }
    | Timer.pause _, resume => resume ())

--| Runs `prog` on a timer a test controls: it starts at nothing, moves on
--| by `step` at each reading, and by what each `pause` is given, so a test
--| never waits. Gives the time at the end beside the result.
def Timer.scripted (step: Duration) (prog: () → {Timer | e} a): {e} (a, Duration) :=
  let run: Nat → {e} (a, Duration) :=
    handle prog() with
      | return result => at => (result, { millis = at })
      | Timer.elapsed _, resume => at => resume { millis = at } (at + step.millis)
      | Timer.pause duration, resume => at => resume () (at + duration.millis)
  run 0
