namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def total (acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..rest] => total (step acc x) rest
def loop (i acc: Nat): Nat → Nat
  | Zero => acc
  | Succ rest =>
    let next := step acc i
    let held := [i, acc, next]
    if i == 5000000 then total 0 held else loop (i + 1) next rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${loop 0 0 n}"
  | _ => Fail.fail "usage: N"
