-- One loop written three ways: plain recursion with an accumulator, std's
-- `State` ability, and `State` beside `Fail` (a check that never fails).
-- `loop.sw MODE N`; every mode prints the same number.
namespace Probe

import Std (Fail, IO, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def plain (i acc: Nat): Nat → Nat
  | Zero => acc
  | Succ rest => plain (i + 1) (step acc i) rest

def stateful (i: Nat): Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    State.modify (acc => step acc i)
    stateful (i + 1) rest

def checked (i: Nat): Nat → {State Nat, Fail} ()
  | Zero => ()
  | Succ rest =>
    let acc := State.get ()
    Fail.ensure (acc < modulus) "out of range"
    State.put (step acc i)
    checked (i + 1) rest

def main(): {IO, Fail} () := match IO.args() with
  | [mode, text] =>
    let n := Fail.need text.toNat "expected a count"
    let answer :=
      if mode == "plain" then plain 0 0 n
      else if mode == "state" then State.exec 0 (() => stateful 0 n)
      else State.exec 0 (() => checked 0 n)
    IO.print "${answer}"
  | _ => Fail.fail "usage: MODE N"
