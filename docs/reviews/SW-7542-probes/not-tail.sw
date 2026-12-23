namespace Probe

import Std (Fail, IO, List, Nat, State)

def number: List Nat → {State Nat} List Nat
  | [] => []
  | [x, ..xs] =>
    let label := State.update (n => (n, n + x % 3))
    [label, ..number xs]

def go (n: Nat): Nat := (State.eval 0 (() => number (List.range 0 n))).length

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
