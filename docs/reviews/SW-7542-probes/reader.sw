namespace Probe

import Std (Empty, Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

ability Ask where
  ask: () → {Ask} Nat

def asking (i acc: Nat): Nat → {Ask} Nat
  | Zero => acc
  | Succ rest => asking (i + 1) (step acc (Ask.ask() + i)) rest

def answer (value: Nat) (prog: () → {Ask} Nat): Nat :=
  handle prog() with
    | return x => x
    | Ask.ask u, k => k value

def go (n: Nat): Nat := answer 0 (() => asking 0 0 n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
