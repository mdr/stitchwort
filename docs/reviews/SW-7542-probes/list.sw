namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def total: List Nat → {State Nat} ()
  | [] => ()
  | [x, ..xs] =>
    State.modify (acc => step acc x)
    total xs

def go (n: Nat): Nat := State.exec 0 (() => total (List.range 0 n))

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
