-- State with Partial through forEach inside each step.
namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def spin (i n: Nat): {State Nat, Partial} () :=
  if i == n then ()
  else
    [i, i + 1].forEach (j => State.modify (acc => (acc + j * j % 7) % modulus))
    spin (i + 1) n

def total (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] => IO.print "${total (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
