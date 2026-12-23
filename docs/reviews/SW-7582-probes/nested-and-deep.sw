namespace Probe

import Std (Fail, IO, List, Nat, State)

def spin (i n: Nat): {State Nat, Partial} () := if i == n then () else (State.modify (acc => acc + i); spin (i + 1) n)

-- A handle site inside a loop that may not finish itself.
def outer (i n acc: Nat): {Partial} Nat := if i == n then acc else outer (i + 1) n (acc + State.exec 0 (() => spin 0 i))

def down: Nat → {State Nat, Partial} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n + 1)
    let below := down m
    below + 1

def spun (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def deep (n: Nat): {Partial} Nat := State.exec 0 (() => down n)

def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text, depth] =>
    IO.print "${outer 0 (Fail.need text.toNat "n") 0}"
    IO.print "${spun (Fail.need depth.toNat "d")}"
    IO.print "${deep (Fail.need depth.toNat "d")}"
  | _ => Fail.fail "usage: N D"
