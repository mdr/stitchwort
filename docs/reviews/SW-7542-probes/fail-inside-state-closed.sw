namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def checked (i: Nat): Nat → {State Nat, Fail} ()
  | Zero => ()
  | Succ rest =>
    let acc := State.get ()
    Fail.ensure (acc < modulus) "out of range"
    State.put (step acc i)
    checked (i + 1) rest

def execClosed (init: Nat) (prog: () → {State Nat} ()): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => st
      | State.get u, k => st => k st st
      | State.put next, k => st => k () next
      | State.modify f, k => st => k () (f st)
  go init

def go (n: Nat): Nat := execClosed 0 (() => (Fail.toResult (() => checked 0 n); ()))

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
