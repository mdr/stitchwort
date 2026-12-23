-- `state-fail` with a failing ability of the program's own, beside std's `State`.
namespace Probe

import Std (Empty, Fail, IO, List, Nat, Result, State)

ability Quit where
  quit: Nat → {Quit} Empty

def Quit.caught (prog: () → {Quit | e} Nat): {e} Result Nat Nat :=
  handle prog() with
    | return x => Ok x
    | Quit.quit n, k => Err n

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def checked (i: Nat): Nat → {State Nat, Quit} ()
  | Zero => ()
  | Succ n =>
    if (State.get ()) < modulus then () else Empty.absurd (Quit.quit i)
    State.modify (acc => step acc i)
    checked (i + 1) n

def go (n: Nat): Nat := match Quit.caught (() => State.exec 0 (() => checked 0 n)) with
  | Ok x => x
  | Err _ => 0

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
