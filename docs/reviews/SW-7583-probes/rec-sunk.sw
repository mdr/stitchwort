namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def total (i: Nat): Nat → {IO} Nat
  | Zero => 0
  | Succ rest => if i == 5000000 then (IO.print "half"; step (total (i + 1) rest) i) else step (total (i + 1) rest) i
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${total 0 n}"
  | _ => Fail.fail "usage: N"
