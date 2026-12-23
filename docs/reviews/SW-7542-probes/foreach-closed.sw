namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def execClosed (init: Nat) (prog: () → {State Nat} ()): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => st
      | State.get u, k => st => k st st
      | State.put next, k => st => k () next
      | State.modify f, k => st => k () (f st)
  go init

def go (n: Nat): Nat := execClosed 0 (() => (List.range 0 n).forEach (i => State.modify (acc => step acc i)))

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
