namespace Pf

import Std (Array, Fail, List, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

type Deque = { left: Array Nat, right: Array Nat }

def weigh (arr: Array Nat) (d: Deque): Nat → Nat
  | 0 => arr.getOr 0 0 + d.left.size
  | Succ n => weigh arr d n

-- Not a tail call: every frame keeps `arr` and `d` (lent to `weigh`, then
-- changed in place) until the depth limit stops the run.
def deep (arr: Array Nat) (d: Deque) (limit: Nat): Nat → {State (Array Nat), Fail} Nat
  | 0 => 0
  | Succ n =>
    State.modify (s => s.push n)
    let here := weigh arr d 1
    if here > limit then Fail.fail "limit" else 1 + deep (arr.set 0 n) ({ d | left = d.left.push n }) limit n + here

def deepPure (arr: Array Nat) (d: Deque): Nat → Nat
  | 0 => 0
  | Succ n =>
    let here := weigh arr d 1
    1 + deepPure (arr.set 0 n) ({ d | left = d.left.push n }) n + here

def main(): {IO} () :=
  let n := hide 3
  let d: Deque := { left = Array.replicate n 1, right = Array.replicate n 2 }
  IO.print "f0 ${deepPure (Array.replicate n 1) d 50}"
  let r0 := Fail.toResult (() => State.run (Array.replicate n 1) (() => deep (Array.replicate n 1) d 60 100))
  IO.print "f1 ${r0.map (p => p.snd + p.fst.size)}"
  let r := Fail.toResult (() =>
    State.run (Array.replicate n 1) (() => deep (Array.replicate n 1) d 1000000000000 100000000000))
  IO.print "f2 ${r.map (p => p.snd)}"
  IO.print "f3 ${deepPure (Array.replicate n 1) d 100000000000}"
