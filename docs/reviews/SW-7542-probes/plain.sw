namespace Probe

import Std (Fail, IO, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def plain (i acc: Nat): Nat → Nat
  | Zero => acc
  | Succ rest => plain (i + 1) (step acc i) rest

def go (n: Nat): Nat := plain 0 0 n

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
