namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Result)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def one (i: Nat): {State Nat, Fail} () :=
  let acc := State.get ()
  Fail.ensure (acc < modulus) "out of range"
  State.put (step acc i)
def each (i: Nat): Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    let caught := Fail.toResult (() => one i)
    each (i + 1) rest
def go (n: Nat): Nat := State.exec 0 (() => each 0 n)
def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
