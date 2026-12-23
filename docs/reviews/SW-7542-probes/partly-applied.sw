namespace Probe

import Std (Fail, IO, List, Nat, State)

-- Partial applications (no direct entry) called each iteration.
def add (x y: Nat): {State Nat} () := State.modify (n => (n + x * y) % 1009)

def loop (fs: List (Nat → {State Nat} ())): Nat → {State Nat} ()
  | Zero => ()
  | Succ m =>
    fs.forEach (f => f m)
    loop fs m

def go (n: Nat): Nat := State.exec 0 (() => loop ([1, 2].map (x => add (x + n % 2))) n)

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
