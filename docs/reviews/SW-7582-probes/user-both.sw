-- A state-like and a failing ability of the program's own, with Partial.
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

def one (i: Nat): {Counter, Quit} Nat :=
  if i % 5 == 0 then Empty.absurd (Quit.quit i) else ()
  Counter.bump (acc => (acc + i * i % 7) % modulus)
  i

def spin (i n: Nat): {Counter, Partial} () :=
  if i == n then ()
  else
    match Quit.caught (() => one i) with
      | Ok _ => spin (i + 1) n
      | Err _ =>
        Counter.bump (acc => acc + 1)
        spin (i + 1) n

def total (n: Nat): {Partial} Nat := Counter.exec 0 (() => spin 0 n)

def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] => IO.print "${total (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
