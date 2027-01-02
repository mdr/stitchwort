-- Deep and long: 1,000,000 operations through nested handlers, resumes that do work after they return, and a failure
-- from deep inside. `STEPS` is the first argument.
import Std (Abort, Emit, Fail, IO, List, Nat, State, Text)

ability Ask where
  ask: Nat → {Ask} Nat

def plain (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | ask n, resume => resume (n % 7)

def after (prog: () → {Ask | e} Nat): {e} Nat :=
  handle prog() with
    | return x => x
    | ask n, resume => resume (n % 7) + 1

def counted (prog: () → {Ask | e} a): {e} (Nat, a) :=
  let run: Nat → {e} (Nat, a) :=
    handle prog() with
      | return x => s => (s, x)
      | ask n, resume => s => resume (n % 7) (s + 1)
  run 0

def sum (k acc: Nat): {Ask} Nat := match k with
  | 0 => acc
  | Succ j => sum j (acc + ask j)

def notTail (k: Nat): {Ask, Fail} Nat := match k with
  | 0 => 0
  | Succ j => if j == 3 then Fail.fail "deep" else ask j + notTail j

def nested (k: Nat): {Fail} Nat := match k with
  | 0 => Fail.fail "bottom"
  | Succ j =>
    match Fail.toResult (() => nested j) with
      | Ok n => n + 1
      | Err why => if k % 2 == 0 then Fail.fail (why ++ ".") else why.length + 1

def main(): {IO} () :=
  let n := (IO.args ()).head.flatMap .toNat |> .getOr 1000
  IO.print "1 ${plain (() => sum n 0)}"
  IO.print "2 ${counted (() => sum n 0)}"
  IO.print "3 ${after (() => sum n 0)}"
  IO.print "4 ${Fail.toResult (() => plain (() => notTail n))}"
  IO.print "5 ${Fail.toResult (() => nested n)}"
  IO.print
    "6 ${State.run 0 (() => plain (() => (0 ..< n).forEach (i => (let k := ask i; State.modify (+ k))))) |> .fst}"
