namespace Probe

import Std (Fail, IO, List, Nat, State)

def number: List Nat → {State Nat} List Nat
  | [] => []
  | [x, ..xs] =>
    let label := State.update (n => (n, n + x % 3))
    [label, ..number xs]

def evalClosed (init: Nat) (prog: () → {State Nat} List Nat): List Nat :=
  let go: Nat → List Nat :=
    handle prog() with
      | return x => st => x
      | State.get u, k => st => k st st
      | State.put next, k => st => k () next
      | State.modify f, k => st => k () (f st)
  go init

def go (n: Nat): Nat := (evalClosed 0 (() => number (List.range 0 n))).length

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
