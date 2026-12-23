namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Result)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def spin (i n acc: Nat): {Partial} Nat := if i == n then acc else spin (i + 1) n (step acc i)
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${spin 0 n 0}"
  | _ => Fail.fail "usage: N"
