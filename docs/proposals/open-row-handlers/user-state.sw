-- `state-fail` with a state-like ability of the program's own, beside std's `Fail`.
namespace Probe

import Std (Fail, IO, List, Nat, Result)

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

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

def checked (i: Nat): Nat → {Counter, Fail} ()
  | Zero => ()
  | Succ n =>
    Fail.ensure ((Counter.look ()) < modulus) "out of range"
    Counter.bump (acc => step acc i)
    checked (i + 1) n

def go (n: Nat): Nat := match Fail.toResult (() => Counter.exec 0 (() => checked 0 n)) with
  | Ok x => x
  | Err _ => 0

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
