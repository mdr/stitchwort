namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def label (i: Nat): Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    let old := State.update (acc => (acc, step acc i))
    label (i + 1) rest

def go (n: Nat): Nat := State.exec 0 (() => label 0 n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
