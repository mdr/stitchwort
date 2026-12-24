-- expect-warning: W-NO-EFFECT
-- A line whose value is a computation that nothing runs does nothing, and says so: a call whose function is worked out by an `if`, a `match` or a field isn't taken for a call that performs, so the line only makes the computation and drops it. Each such line below warns, in a block, through a pipe and in a handler's body; `main` shows that none of them prints. The same calls written with the function's name, or with the branches calling, perform and don't warn.
import Std (Fail, IO, Nat)

type Box = { n: Nat }

def Box.hello (box: Box): {IO} () := IO.print "hello ${box.n}"

def Box.note (box: Box) (times: Nat := 1): {IO} () := IO.print "note ${box.n} ${times}"

def ifHead (box: Box) (n: Nat): {IO} Nat :=
  (if n == 0 then Box.hello else Box.hello) box
  1

def ifHeadDefault (box: Box) (n: Nat): {IO} Nat :=
  (if n == 0 then Box.note else Box.hello) box
  2

def matchHead (box: Box) (n: Nat): {IO} Nat :=
  (match n with
        | 0 => Box.note
        | _ => Box.hello) box
  3

def fieldHead (box: Box): {IO} Nat :=
  (Box.hello, 1).fst box
  4

def piped (box: Box) (n: Nat): {IO} Nat :=
  box |> (if n == 0 then Box.hello else Box.hello)
  5

def inHandler (box: Box) (n: Nat): {IO} Nat := Fail.orElse 0 (() =>
  (if n == 0 then Box.hello else Box.hello) box
  Fail.fail "stop")

def inSequence (box: Box) (n: Nat): {IO} Nat := ((if n == 0 then Box.hello else Box.hello) box; 6)

def branchesCall (box: Box) (n: Nat): {IO} Nat :=
  if n == 0 then box.note else box.hello
  7

def byName (box: Box): {IO} Nat :=
  Box.hello box
  box.note
  8

def main(): {IO} () :=
  let box: Box := { n = 5 }
  IO.print "${ifHead box 0} ${ifHeadDefault box 0} ${matchHead box 0} ${fieldHead box} ${piped box 0}"
  IO.print "${inHandler box 0} ${inSequence box 0}"
  IO.print "${branchesCall box 0} ${byName box}"
