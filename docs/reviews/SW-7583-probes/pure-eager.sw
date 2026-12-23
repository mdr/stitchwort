namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)

def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def loop (i acc: Nat): Nat → Nat
  | Zero => acc
  | Succ rest =>
    let next := step acc i
    let other := step (step (step next i) i) i
    if i == 5000000 then other else loop (i + 1) next rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${loop 0 0 n}"
  | _ => Fail.fail "usage: N"
