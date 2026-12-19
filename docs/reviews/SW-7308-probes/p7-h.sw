namespace Ph

import Std (Array, Fail, List, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

-- The state handler holds the array; the body changes it through `modify`.
def pushes: Nat → {State (Array Nat)} Nat
  | 0 => 0
  | Succ n =>
    State.modify (s => s.push n)
    pushes n

def pushesFail (limit: Nat): Nat → {State (Array Nat), Fail} Nat
  | 0 => 0
  | Succ n =>
    State.modify (s => s.push n)
    if n > limit then Fail.fail "limit" else pushesFail limit n

def pushesDeep (limit: Nat): Nat → {State (Array Nat), Fail} Nat
  | 0 => 0
  | Succ n =>
    State.modify (s => s.push n)
    if n > limit then Fail.fail "limit" else 1 + pushesDeep limit n

def main(): {IO} () :=
  let n := hide 3000
  let r1 := State.run (Array.replicate 1 0) (() => pushes n)
  IO.print "h1 ${r1.fst.size}"
  let r2 := Fail.toResult (() => State.run (Array.replicate 1 0) (() => pushesFail n n))
  IO.print "h2 ${r2.map (p => p.fst.size)}"
  let r3 := Fail.toResult (() => State.run (Array.replicate 1 0) (() => pushesDeep n n))
  IO.print "h3 ${r3.map (p => p.fst.size)}"
  let r4 := State.run (Array.replicate 1 0) (() => Fail.toResult (() => pushesDeep n n))
  IO.print "h4 ${r4.fst.size}"
