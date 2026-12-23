namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def noisy (acc i: Nat): {IO} Nat := if i == 5000000 then (IO.print "half"; step acc i) else step acc i
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${(List.range 0 n).foldLeft 0 noisy}"
  | _ => Fail.fail "usage: N"
