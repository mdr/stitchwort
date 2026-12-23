namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def total (i n: Nat): {IO, Partial} Nat := if i == n then 0 else step (total (i + 1) n) i
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${total 0 n}"
  | _ => Fail.fail "usage: N"
