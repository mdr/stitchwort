namespace Probe

import Std (Empty, Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def stateful (i: Nat): Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    State.modify (acc => step acc i)
    stateful (i + 1) rest

def execBy (m init: Nat) (prog: () → {State Nat} ()): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => st
      | State.get u, k => st => k st st
      | State.put next, k => st => k () next
      | State.modify f, k => st => k () (f st % m)
  go init

def go (n: Nat): Nat := execBy (n + modulus) 0 (() => stateful 0 n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
