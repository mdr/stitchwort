namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Result)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def noisy (i acc: Nat): Nat → {IO} Nat
  | Zero => acc
  | Succ rest =>
    let next := step acc i
    if i == 5000000 then IO.print "half" else ()
    noisy (i + 1) next rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${noisy 0 0 n}"
  | _ => Fail.fail "usage: N"
