-- What the clock, the log and the work mean: a pretend world, and handlers that print, limit and stop.
namespace Jobs
import Std (Abort, Fail, IO, List, Nat, Option, Result, State, Text)

type Entry = { at: Nat, event: Event }

-- A world in which nothing really waits. The log is newest first.
type World = {
  clock: Nat := 0,
  worked: Nat := 0,
  waited: Nat := 0,
  log: List Entry := []
}

def World.wait (world: World) (time: Nat): World := { world | clock = world.clock + time, waited = world.waited + time }

def World.work (world: World) (time: Nat): World := { world | clock = world.clock + time, worked = world.worked + time }

def World.note (world: World) (event: Event): World := { world | log = [{ at = world.clock, event }, ..world.log] }

def pretendClock (prog: () → {Clock, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | now (), resume => resume (State.get ()).clock
    | wait time, resume =>
      State.modify (.wait time)
      resume ()

def collectLog (prog: () → {Log, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | say event, resume =>
      State.modify (.note event)
      resume ()

def printLog (prog: () → {Log, State World, IO | e} a): {State World, IO | e} a :=
  handle prog() with
    | return result => result
    | say event, resume =>
      IO.print (Entry.line { at = (State.get ()).clock, event })
      resume ()

-- What a job does: it fails as often as its line in the file says.
def doJob (job: Job) (number: Nat): {Fail} () :=
  if number ≤ job.failures then Fail.fail "failure ${number} of ${job.failures}"
  ()

-- Catches a failure and gives it as a value.
def caught (prog: () → {Fail | e} a): {e} Result a Text :=
  handle prog() with
    | return result => Ok result
    | Fail.stop why, _ => Err why

def pretendWork (prog: () → {Work, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | attempt (job, number), resume =>
      State.modify (.work job.duration)
      resume (caught (() => doJob job number))

-- Runs a program in the pretend world: the world afterwards and the result.
def simulate (world: World) (prog: () → {Clock, Log, Work} a): (World, a) :=
  State.run world (() => pretendWork (() => collectLog (() => pretendClock prog)))

-- Stops at a time: a pause that would go on beyond it is cut short.
def untilPause (limit: Nat) (prog: () → {Clock, Abort | e} a): {Clock, Abort | e} a :=
  handle prog() with
    | return result => result
    | now (), resume => resume (now ())
    | wait time, resume =>
      let left := limit - now ()
      if time > left then
        wait left
        Abort.abort ()
      wait time
      resume ()

-- Stops before a try that would end after a time.
def untilTry (limit: Nat) (prog: () → {Work, Clock, Abort | e} a): {Work, Clock, Abort | e} a :=
  handle prog() with
    | return result => result
    | attempt (job, number), resume =>
      if now () + job.duration > limit then Abort.abort ()
      resume (attempt (job, number))

def until (limit: Nat) (prog: () → {Clock, Work | e} a): {Clock, Work | e} Option a :=
  Abort.toOption (() => untilPause limit (() => untilTry limit prog))

type Spent (a: Type) = { used: Nat, result: Option a }

-- Counts the time worked, and stops before a try that would take it over the budget. `used` is what is spent already.
def budgetedFrom (used budget: Nat) (prog: () → {Work | e} a): {Work | e} Spent a :=
  let run: Nat → {Work | e} Spent a :=
    handle prog() with
      | return result => used => { used, result = Some result }
      | attempt (job, number), resume => used =>
        if used + job.duration > budget then { used, result = None }
        else resume (attempt (job, number)) (used + job.duration)
  run used

def budgeted (budget: Nat) (prog: () → {Work | e} a): {Work | e} Spent a := budgetedFrom 0 budget prog

def Event.line: Event → Text
  | Trying name number => "${name}: try ${number}"
  | Failed name number why => "${name}: try ${number} failed (${why})"
  | Pausing name pause => "${name}: pausing for ${pause}"
  | Succeeded name tries => "${name}: done after ${tries}"
  | GaveUp name tries => "${name}: given up after ${tries}"
  | Cancelled name tries => "${name}: cancelled after ${tries}"
  | Idle time => "nothing to do until ${time}"
  | Remark text => text

def Entry.line (entry: Entry): Text := "[${entry.at}] ${entry.event.line}"
