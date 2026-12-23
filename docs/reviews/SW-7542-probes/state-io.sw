namespace Probe

import Std (Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def noisy (i: Nat): Nat → {State Nat, IO} ()
  | Zero => ()
  | Succ rest =>
    State.modify (acc => step acc i)
    if i == 5000000 then IO.print "half" else ()
    noisy (i + 1) rest

def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    let total := State.exec 0 (() => noisy 0 n)
    IO.print "${total}"
  | _ => Fail.fail "usage: N"
