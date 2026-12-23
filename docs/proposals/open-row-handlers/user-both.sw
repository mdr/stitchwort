-- `state-fail` with a state-like and a failing ability of the program's own.
namespace Probe

import Std (Empty, Fail, IO, List, Nat, Result)

ability Counter where
  look: () → {Counter} Nat
  bump: (Nat → Nat) → {Counter} ()

def Counter.exec (init: Nat) (prog: () → {Counter | e} ()): {e} Nat :=
  let go: Nat → {e} Nat :=
    handle prog() with
      | return _ => total => total
      | Counter.look _, k => total => k total total
      | Counter.bump f, k => total => k () (f total)
  go init

ability Quit where
  quit: Nat → {Quit} Empty

def Quit.caught (prog: () → {Quit | e} Nat): {e} Result Nat Nat :=
  handle prog() with
    | return x => Ok x
    | Quit.quit n, k => Err n

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def checked (i: Nat): Nat → {Counter, Quit} ()
  | Zero => ()
  | Succ n =>
    if (Counter.look ()) < modulus then () else Empty.absurd (Quit.quit i)
    Counter.bump (acc => step acc i)
    checked (i + 1) n

def go (n: Nat): Nat := match Quit.caught (() => Counter.exec 0 (() => checked 0 n)) with
  | Ok x => x
  | Err _ => 0

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
