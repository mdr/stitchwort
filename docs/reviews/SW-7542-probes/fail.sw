namespace Probe

import Std (Fail, IO, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def checked (i acc: Nat): Nat → {Fail} Nat
  | Zero => acc
  | Succ rest =>
    Fail.ensure (acc < modulus) "out of range"
    checked (i + 1) (step acc i) rest

def go (n: Nat): Nat := match Fail.toResult (() => checked 0 0 n) with
  | Ok x => x
  | Err _ => 0

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
