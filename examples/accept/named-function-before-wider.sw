-- A named function given to a call before a function that performs more
-- (SW-8721). The call's row has the abilities of both, as it has with a lambda
-- in the name's place: the name doesn't say that the row is its own and no more.
import Std (Clock, Emit, Fail, Http, IO, Instant, List, Nat, Result, Text)
import Std.Http (Client, Request, Response)

def work (): {Emit Text, Fail} Nat :=
  Emit.emit "started"
  Fail.fail "no more"

def named (): {IO, Fail} Nat := Emit.forEach IO.printError (() => work ())

def lambda (): {IO, Fail} Nat := Emit.forEach (line => IO.printError line) (() => work ())

theorem sameProgram: named = lambda := byComputing

def answer (request: Request): {Emit Text} Response :=
  Emit.emit "asked"
  Http.okText "text/plain" "7"

--| `answer` performs `Emit`, and the program round it needs the clock as well.
def asked (): (List Text, Nat) := Emit.toListIn (() =>
  Clock.fixed (Instant.ofSeconds 0) (() => Client.answeredBy answer (() => (Clock.now ()).toSeconds.natAbs)))

test "the named function's abilities and the program's" := asked () == ([], 0)

def twice (f: Nat → {e} ()) (g h: () → {e} ()): {e} () :=
  f 1
  g ()
  h ()

def say (n: Nat): {Emit Nat} () := Emit.emit n
def stop (): {Fail} () := Fail.fail "stop"

--| Two names, each with an ability that the other lacks.
def both (): {IO, Emit Nat, Fail} () := twice say stop (() => IO.print "both")
