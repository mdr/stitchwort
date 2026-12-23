namespace Probe

import Std (Fail, IO, List, Nat, Result, State)

-- Fail caught inside the State loop, once an iteration, State used under it.
def one (i: Nat): {State Nat, Fail} () :=
  Fail.ensure (i > 0) "zero"
  State.modify (n => (n + i) % 1009)

def loop: Nat → {State Nat} ()
  | Zero => ()
  | Succ m =>
    let r := Fail.toResult (() => one m)
    loop m

def go (n: Nat): Nat := State.exec 0 (() => loop n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
