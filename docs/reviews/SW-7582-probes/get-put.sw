-- State with Partial through get and put, and a helper that is not partial.
namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def add (i: Nat): {State Nat} () :=
  let acc := State.get ()
  State.put ((acc + i * i % 7) % modulus)

def spin (i n: Nat): {State Nat, Partial} () :=
  if i == n then ()
  else
    add i
    spin (i + 1) n

def total (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] => IO.print "${total (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
