namespace Probe

import Std (Array, Fail, IO, List, Nat, State)

def bump (size: Nat): Nat → {State (Array Nat)} ()
  | Zero => ()
  | Succ m =>
    State.modify (a => a.set (m % size) (a.getOr (m % size) 0 + m))
    bump size m

def swap (size: Nat): Nat → {State (Array Nat)} ()
  | Zero => ()
  | Succ m =>
    State.update (a => ((), a.set (m % size) m))
    swap size m

def go (n: Nat): Nat :=
  let a := State.exec (Array.replicate 5000 0) (() => bump 5000 n)
  let b := State.exec a (() => swap 5000 n)
  b.getOr 3 0 + b.size

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
