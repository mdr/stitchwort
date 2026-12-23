namespace Probe

import Std (Empty, Fail, IO, List, Nat, State)

def modulus: Nat := 1000000007

def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus

ability Flag where
  flip: () → {Flag} ()

def Flag.run (init: Bool) (prog: () → {Flag | e} a): {e} a :=
  let go: Bool → {e} a :=
    handle prog() with
      | return x => flag => x
      | Flag.flip u, k => flag => k () (not flag)
  go init

def both (i: Nat): Nat → {State Nat, Flag} ()
  | Zero => ()
  | Succ rest =>
    State.modify (acc => step acc i)
    Flag.flip ()
    both (i + 1) rest

def go (n: Nat): Nat := State.exec 0 (() => Flag.run True (() => both 0 n))

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
