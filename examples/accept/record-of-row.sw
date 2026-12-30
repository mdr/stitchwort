-- A record whose field performs a row that is the record's parameter: the row
-- is found from what is given, and a call of the field performs it, where the
-- record is made, passed on and has an ability taken out (SW-7761).
import Std (Text)
import Std.Effect (Effects)

ability Log where
  log: Text → {Log} ()

ability Tell where
  tell: Text → {Tell} ()

type Step (e: Effects) = { run: () → {e} Nat }

def Log.quiet (prog: () → {Log | e} r): {e} r :=
  handle prog() with
    | return x => x
    | Log.log _, k => k ()

def step (run: () → {e} Nat): Step e := { run = run }

def runStep (s: Step e): {e} Nat := s.run ()

def passedOn [e: Effects] (s: Step e): Step e := s

def quieted (f: () → {Log | e} Nat): Step e := { run = () => Log.quiet f }

def loud(): {Log} Nat :=
  Log.log "hi"
  1

def called(): {Log} Nat := (passedOn (step loud)).run () + 1

def besideAnother(): {Log, Tell} Nat :=
  let one := step loud
  runStep one + one.run ()

def performsNothing: Nat := (quieted loud).run ()

def performsTheRest(): {Tell} Nat :=
  (quieted (() =>
        Tell.tell "a"
        loud())).run ()

test "the field performs the row" := Log.quiet called == 2

test "an ability taken out of it" := performsNothing == 1
