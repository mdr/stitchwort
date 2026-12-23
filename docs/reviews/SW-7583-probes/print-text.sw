namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def loop (i: Nat): Nat → {IO} ()
  | Zero => ()
  | Succ rest =>
    IO.print "${i}"
    loop (i + 1) rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    loop 0 n
  | _ => Fail.fail "usage: N"
