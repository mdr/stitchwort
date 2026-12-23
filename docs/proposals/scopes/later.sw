-- Option B with the program's own closing actions (docs/proposals/scopes.md
-- §3.3): `Later.run` keeps a list of things to do at its end, newest first,
-- as Haskell's ResourceT, ZIO's and Kyo's Scope do. At the edge of the
-- program it sees every way out that a handler inside it can take. Further
-- in, it is skipped and repeated just as `closing` is.
namespace Later

import Std (Empty, List, Nat, Text)

--| The world the closing actions act on: a log.
ability Log where
  say: Text → {Log} ()

ability Later where
  -- an action for the end of the enclosing `Later.run`
  defer: (() → {Log} ()) → {Later} ()

--| Stops the program where it stands: its handler never resumes.
ability Stop where
  now: Text → {Stop} Empty

ability Choose where
  either: () → {Choose} Bool

def runAll: List (() → {Log} ()) → {Log} ()
  | [] => ()
  | [action, ..older] =>
    action ()
    runAll older

--| Runs `body`, then everything it deferred, newest first.
def Later.run (body: () → {Later, Log | e} a): {Log | e} a :=
  let go: List (() → {Log} ()) → {Log | e} a :=
    handle body() with
      | return result => pending =>
        runAll pending
        result
      | Later.defer action, resume => pending => resume () [action, ..pending]
  go []

def logged (prog: () → {Log | e} a): {e} (List Text, a) :=
  let go: List Text → {e} (List Text, a) :=
    handle prog() with
      | return result => log => (log, result)
      | Log.say line, resume => log => resume () (log ++ [line])
  go []

def stopped (prog: () → {Stop | e} Text): {e} Text :=
  handle prog() with
    | return result => result
    | Stop.now why, _ => "stopped: ${why}"

def bothWays (prog: () → {Choose | e} a): {e} List a :=
  handle prog() with
    | return result => [result]
    | Choose.either (), resume => resume True ++ resume False

--| A log scope: a line now and a line at the end of the enclosing run.
def scope (name: Text): {Later, Log} () :=
  Log.say "${name}: start"
  Later.defer (() => Log.say "${name}: end")

test "at the edge, a drop inside: both scopes end, newest first" :=
  logged (() =>
    Later.run (() =>
      stopped (() =>
        scope "request"
        scope "transaction"
        let _: () := Empty.absurd (Stop.now "time limit")
        "done")))
    == (["request: start", "transaction: start", "transaction: end", "request: end"], "stopped: time limit")

test "at the edge, resumed twice inside: each scope ends once" :=
  logged (() =>
    Later.run (() =>
      bothWays (() =>
        scope "request"
        if Choose.either () then "this" else "that")))
    == (["request: start", "request: end"], ["this", "that"])

test "further in, a drop outside the run: nothing ends" :=
  logged (() =>
    stopped (() =>
      Later.run (() =>
        scope "request"
        let _: () := Empty.absurd (Stop.now "time limit")
        "done")))
    == (["request: start"], "stopped: time limit")

test "further in, resumed twice from outside the run: ended twice" :=
  logged (() =>
    bothWays (() =>
      Later.run (() =>
        scope "request"
        if Choose.either () then "this" else "that")))
    == (["request: start", "request: end", "request: end"], ["this", "that"])
