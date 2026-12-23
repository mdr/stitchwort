namespace Probe

import Std (Empty, Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def spin (i n: Nat): {State Nat, Partial} () :=
  if i == n then () else (State.modify (acc => step acc i); spin (i + 1) n)

def total (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${total n}"
  | _ => Fail.fail "usage: N"
