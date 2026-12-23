namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def total (acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..rest] => total ((acc + x) % 1000) rest
def loop (i: Nat): Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    let s := State.get ()
    let held := [i, s, rest]
    if s == 5000000 then State.put (total 0 held) else State.put ((s + i) % 1000)
    loop (i + 1) rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${State.exec 0 (() => loop 0 n)}"
  | _ => Fail.fail "usage: N"
