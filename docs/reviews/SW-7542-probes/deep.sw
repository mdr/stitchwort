namespace Probe

import Std (Fail, IO, List, Nat, State)

def deep: Nat → {State Nat} Nat
  | Zero => 0
  | Succ m =>
    State.modify (n => n + 1)
    1 + deep m

def go (n: Nat): Nat := State.eval 0 (() => deep n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
