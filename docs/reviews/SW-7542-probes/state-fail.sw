namespace Probe

import Std (Fail, IO, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def checked (i: Nat): Nat → {State Nat, Fail} ()
  | Zero => ()
  | Succ rest =>
    let acc := State.get ()
    Fail.ensure (acc < modulus) "out of range"
    State.put (step acc i)
    checked (i + 1) rest

def go (n: Nat): Nat := match Fail.toResult (() => State.exec 0 (() => checked 0 n)) with
  | Ok x => x
  | Err _ => 0

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
