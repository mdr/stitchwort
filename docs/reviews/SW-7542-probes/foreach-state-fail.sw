namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def go (n: Nat): Nat :=
  match Fail.toResult (() =>
    State.exec 0 (() =>
      (List.range 0 n).forEach (i => (Fail.ensure (i < modulus) "big"; State.modify (acc => step acc i))))) with
    | Ok x => x
    | Err _ => 0

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
