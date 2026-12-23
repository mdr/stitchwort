namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Result)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
ability Both where
  get: () → {Both} Nat
  put: Nat → {Both} ()
  halt: Text → {Both} Empty
def execBoth (init: Nat) (prog: () → {Both} ()): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => st
      | Both.get u, k => st => k st st
      | Both.put next, k => st => k () next
      | Both.halt message, k => st => 0
  go init
def attempt (prog: () → {Both} a): {Both} Result a Text :=
  handle prog() with
    | return x => Ok x
    | Both.get u, k => k (Both.get ())
    | Both.put next, k => k (Both.put next)
    | Both.halt message, k => Err message
def one (i: Nat): {Both} () :=
  let acc := Both.get ()
  if acc < modulus then () else Empty.absurd (Both.halt "out of range")
  Both.put (step acc i)
def each (i: Nat): Nat → {Both} ()
  | Zero => ()
  | Succ rest =>
    let caught := attempt (() => one i)
    each (i + 1) rest
def go (n: Nat): Nat := execBoth 0 (() => each 0 n)
def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
