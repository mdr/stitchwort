namespace Probe

import Std (Bool, Char, Empty, Fail, IO, List, Nat, Option, State)

ability Src where
  next: () → {Src} Nat
  quit: () → {Src} Empty

def total (n acc: Nat): {Src} Nat := match n with
  | Zero => acc
  | Succ m => total m (acc + Src.next ())

def runSrc (init: Nat) (prog: () → {Src} Nat): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => x
      | Src.next u, k => st => k st (st + 1)
      | Src.quit u, k => st => 0
  go init

def outer: Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    let seen := State.get ()
    let got := runSrc seen (() => total 20 0)
    State.put ((seen + got) % 1000)
    outer rest

def go (n: Nat): Nat := State.exec 0 (() => outer n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
