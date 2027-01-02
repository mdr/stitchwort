-- Resumes kept and run later: threads that take turns, a resume kept in a Map, one run from inside another handler.
import Std (Abort, Array, Emit, Fail, IO, List, Map, Nat, Option, State, Text)

-- Threads with the log threaded through by hand, since a kept resume that performs abilities is refused
-- (keep-a-resume.sw): the handlers for State and Emit are inside each thread.
ability Turns where
  pass: Nat → {Turns} Nat

type Thread = | Ended (log: List Text) | Waits (give: Nat) (go: Nat → Thread)

def thread (prog: () → {Turns} List Text): Thread :=
  handle prog() with
    | return log => Ended log
    | pass n, resume => Waits n (got => resume got)

def rounds (fuel carried: Nat) (threads: List Thread): List (List Text) := match fuel with
  | 0 => [["out of fuel"]]
  | Succ fuel =>
    match threads with
      | [] => []
      | [Ended log, ..more] => [log, ..rounds fuel carried more]
      | [Waits give go, ..more] => rounds fuel (carried + give) (more ++ [go carried])

def worker (me steps: Nat): {Turns, State (Array Nat), Emit Text} () := match steps with
  | 0 => Emit.emit "${me} ends ${State.get ()}"
  | Succ more =>
    State.modify (a => a.set (steps % 4) (a.getOr 0 0 + steps))
    let got := pass (me + steps)
    State.modify (a => a.set 0 got)
    Emit.emit "${me}:${steps}:${got}"
    worker me more

def turns (): List (List Text) :=
  rounds 40 1
    ([(0, 2), (1, 3), (2, 1)].map (((me, steps)) =>
      thread (() => Emit.toListIn (() => State.run (Array.replicate 4 0) (() => worker me steps)) |> .fst)))

-- a resume kept in a map, run more than once and out of order
def kept (): List Text :=
  let suspended :=
    ["a", "b", "c"].map (word => (word, suspend (() => (let n := ask 1; let m := ask (n + 1); "${word}${n}${m}"))))
  let table := suspended.toMap
  [("a", 3), ("b", 2), ("a", 1), ("c", 9)].map ((word, n) =>
    match table.get word with
      | Some (Asked _ go) =>
        (match go n with
          | Asked k more => (more (k * 10)).text
          | done => done.text)
      | _ => "none")

ability Ask where
  ask: Nat → {Ask} Nat

type Waiting = | Done (text: Text) | Asked (what: Nat) (go: Nat → Waiting)

def Waiting.text (waiting: Waiting): Text := match waiting with
  | Done text => text
  | Asked n _ => "asks ${n}"

def suspend (prog: () → {Ask} Text): Waiting :=
  handle prog() with
    | return text => Done text
    | ask n, resume => Asked n (answer => resume answer)

-- an array made before the question is changed after each answer: each run has its own
def own (): List (List Nat) :=
  let waiting :=
    suspendArray (() => (let a := Array.replicate 3 0; let b := a.set 0 (ask 5); b.set 1 (ask 6 + b.getOr 0 0)))
  [1, 2].flatMap (n =>
    match waiting with
      | Held go => [3, 4].map (m =>
        match go n with
          | Held more =>
            (match more m with
              | Held _ => []
              | Got a => a.toList)
          | Got a => a.toList)
      | Got a => [a.toList])

type Holding = | Got (a: Array Nat) | Held (go: Nat → Holding)

def suspendArray (prog: () → {Ask} Array Nat): Holding :=
  handle prog() with
    | return a => Got a
    | ask _, resume => Held (n => resume n)

def main(): {IO} () :=
  IO.print "1 ${turns ()}"
  IO.print "2 ${kept ()}"
  IO.print "3 ${own ()}"
