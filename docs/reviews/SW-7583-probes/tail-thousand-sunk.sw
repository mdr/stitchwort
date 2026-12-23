namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def loop (i acc: Nat): Nat → {IO} Nat
  | Zero => acc
  | Succ rest =>
    if i % 1000 == 0 then (IO.print "half"; loop (i + 1) (step acc i) rest) else loop (i + 1) (step acc i) rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${loop 0 0 n}"
  | _ => Fail.fail "usage: N"
