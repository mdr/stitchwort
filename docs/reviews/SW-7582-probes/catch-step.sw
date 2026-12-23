-- State with Partial and Fail, a catch each step.
namespace Probe

import Std (Fail, IO, List, Nat, Result, State)

def modulus: Nat := 1000000007

def one (i: Nat): {State Nat, Fail} () :=
  Fail.ensure (i % 5 ≠ 0) "five"
  State.modify (acc => (acc + i * i % 7) % modulus)

def spin (i n: Nat): {State Nat, Partial} () :=
  if i == n then ()
  else
    let r := Fail.toResult (() => one i)
    match r with
      | Ok _ => spin (i + 1) n
      | Err _ =>
        State.modify (acc => acc + 1)
        spin (i + 1) n

def total (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] => IO.print "${total (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
