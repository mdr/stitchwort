namespace Probe

import Std (Fail, IO, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def stateful (i: Nat): Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    State.modify (acc => step acc i)
    stateful (i + 1) rest

def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${State.exec 0 (() => stateful 0 n)}"
  | _ => Fail.fail "usage: N"
