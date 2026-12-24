-- A record of functions, for a type with a row parameter: the row has the
-- abilities of all the fields, whichever comes first, and each field is
-- converted to it (SW-7737). So for a constructor's arguments.
import Std (Effect, IO, List, Nat, Text)

ability Tick where
  tick: () → {Tick} Nat

ability Log where
  log: Text → {Log} ()

ability Ask where
  ask: Nat → {Ask} Nat

def ticking (n: Nat) (prog: () → {Tick | e} a): {e} a :=
  handle prog() with
    | return r => r
    | tick (), resume => resume n

def logging (prog: () → {Log | e} a): {e} (a, List Text) :=
  handle prog() with
    | return r => (r, [])
    | log line, resume =>
      let (r, lines) := resume ()
      (r, [line, ..lines])

def asking (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return r => r
    | ask n, resume => resume (n * 10)

type Host (r: Effect.Effects) = { elapsed: () → {r} Nat, say: Text → {r} () }

def Host.run (host: Host r): {r} Nat :=
  let n := host.elapsed ()
  host.say "at ${n}"
  n

type Service (r: Effect.Effects) = { host: Host r, look: Nat → {r} Nat }

def Service.run (service: Service r): {r} Nat := service.look service.host.run

type Late (r: Effect.Effects) = { look: Nat → {r} Nat, host: Host r }

type Sized (r: Effect.Effects) = {
  look: Nat → {r} Nat,
  size: Nat := 3,
  say: Text → {r} ()
}

type Several (r: Effect.Effects) = {
  looks: List (Nat → {r} Nat),
  say: Text → {r} ()
}

type Parts (r: Effect.Effects) =
  | MkParts (elapsed: () → {r} Nat) (say: Text → {r} ())
  | NoParts

def Parts.run (parts: Parts r): {r} Nat := match parts with
  | MkParts elapsed say => Host.run { elapsed, say }
  | NoParts => 0

-- Each group has a row of its own.
type Apart (r s: Effect.Effects) = {
  first: () → {r} Nat,
  second: () → {s} Nat,
  say: Text → {s} (),
  look: Nat → {r} Nat
}

def Apart.first' (apart: Apart r s): {r} Nat := apart.look (apart.first ())

def Apart.second' (apart: Apart r s): {s} Nat := Host.run { elapsed = apart.second, say = apart.say }

def later (n: Nat): {Tick} Nat := Tick.tick () + n

def double (n: Nat): Nat := n * 2

def two (): {Tick, Log} Nat := Host.run { elapsed = Tick.tick, say = Log.log }

def three (): {Tick, Log, Ask} Nat :=
  let service: Service _ := { look = Ask.ask, host = { say = Log.log, elapsed = Tick.tick } }
  service.run

def lateHost (): {Tick, Log, Ask} Nat :=
  let late: Late _ := { look = Ask.ask, host = { elapsed = Tick.tick, say = Log.log } }
  late.look late.host.run

-- A lambda among named functions, and an `if`.
def mixed (b: Bool): {Tick, Log, Ask} Nat :=
  Host.run { elapsed = if b then Tick.tick else () => Ask.ask 1, say = line => Log.log "${line}!" }

-- A field left out, for its default.
def sized (): {Log, Ask} Nat :=
  let sized: Sized _ := { look = Ask.ask, say = Log.log }
  sized.say "sized"
  sized.look sized.size

-- A list of functions as a field.
def several (): {Tick, Log, Ask} Nat :=
  let several: Several _ := { looks = [double, Ask.ask, later], say = Log.log }
  several.say "several"
  several.looks.sumBy (look => look 1)

-- The caller's own abilities, and one more.
def open (elapsed: () → {e} Nat): {Log | e} Nat := Host.run { elapsed, say = Log.log }

def arguments (): {Tick, Log} Nat :=
  (MkParts Tick.tick Log.log).run + (MkParts (say := Log.log) (elapsed := Tick.tick)).run

-- `first'` performs `Tick` and `Ask` only, and `second'` `Tick` and `Log`.
def groups (): {Tick, Log, Ask} Nat :=
  let apart: Apart _ _ := { first = Tick.tick, second = Tick.tick, say = Log.log, look = Ask.ask }
  let first: () → {Tick, Ask} Nat := () => apart.first'
  let second: () → {Tick, Log} Nat := () => apart.second'
  first () + second ()

def run (prog: () → {Tick, Log, Ask} Nat): (Nat, List Text) := logging (() => ticking 4 (() => asking prog))

test "two fields" := run two = (4, ["at 4"])

test "a record in a record, first or last" := run three = (40, ["at 4"]) ∧ run lateHost = (40, ["at 4"])

test "an if and a lambda" := run (() => mixed True) = (4, ["at 4!"]) ∧ run (() => mixed False) = (10, ["at 10!"])

test "a default and a list" := run sized = (30, ["sized"]) ∧ run several = (17, ["several"])

test "an open row" := run (() => open (() => Ask.ask 2)) = (20, ["at 20"])

test "a constructor's arguments" := run arguments = (8, ["at 4", "at 4"])

test "two row parameters" := run groups = (44, ["at 4"])

def main (): {IO} () :=
  IO.print "${run two} ${run three} ${run lateHost} ${run sized}"
  IO.print "${run several} ${run arguments} ${run groups} ${run (() => mixed False)}"
