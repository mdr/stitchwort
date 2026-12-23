namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def go (acc: Nat): List Nat → {IO} Nat
  | [] => acc
  | [i, ..rest] => if i == 5000000 then (IO.print "half"; go (step acc i) rest) else go (step acc i) rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${go 0 (List.range 0 n)}"
  | _ => Fail.fail "usage: N"
