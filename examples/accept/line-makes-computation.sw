-- expect-warning: W-NO-EFFECT
-- A line that makes a computation which can't run where it stands does nothing, and says so. A call whose function is worked out by an `if`, a `match` or a field runs when its abilities are the enclosing function's (`examples/accept/computed-function-call-runs.sw`); where they aren't, as in a function without `IO`, the line only makes the computation and drops it, with a warning. The same holds for a call at the end of a branch (`inBranch`, `inBothBranches`). `main` shows that no such line prints, and that the same call does in a function with `IO`.
import Std (Fail, IO, Nat)

type Box = { n: Nat }

def Box.hello (box: Box): {IO} () := IO.print "hello ${box.n}"

def Box.note (box: Box) (times: Nat := 1): {IO} () := IO.print "note ${box.n} ${times}"

def inPure (box: Box) (n: Nat): Nat :=
  (if n == 0 then Box.hello else Box.hello) box
  1

def inAnotherRow (box: Box) (n: Nat): {Fail} Nat :=
  (match n with
        | 0 => Box.note
        | _ => Box.hello) box
  2

def allowed (box: Box) (n: Nat): {IO} Nat :=
  (if n == 0 then Box.note else Box.hello) box
  3

def inBranch (box: Box) (n: Nat): Nat :=
  if n == 0 then (if n == 0 then Box.hello else Box.hello) box else ()
  4

def inBothBranches (box: Box) (n: Nat): Nat :=
  if n == 0 then (if n == 0 then Box.hello else Box.hello) box else (if n == 0 then Box.hello else Box.hello) box
  5

def main(): {IO} () :=
  let box: Box := { n = 5 }
  IO.print
    "${inPure box 0} ${Fail.orElse 0 (() => inAnotherRow box 0)} ${allowed box 0} ${inBranch box 0} ${inBothBranches box 0}"
