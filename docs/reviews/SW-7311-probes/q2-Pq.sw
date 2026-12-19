namespace Pq

import Std (Array, Fail, List, Nat, Result, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

ability St (s: Type) where
  get: () → {St s} s
  put: s → {St s} ()
  modify: (s → s) → {St s} ()

def St.runEager (init: s) (prog: () → {St s | e} a): {e} Pair s a :=
  let go: s → {e} Pair s a :=
    handle prog() with
      | return x => st => (st, x)
      | St.get u, k => st => k st st
      | St.put st2, k => st => k () st2
      | St.modify f, k => st =>
        let st2 := f st
        k () st2
  go init

def pushes: Nat → {St (Array Nat)} Nat
  | 0 => 0
  | Succ n =>
    St.modify (s => s.push n)
    pushes n

-- Not a tail call after the operation, with a later failure that is caught.
def pushesDeep (limit: Nat): Nat → {St (Array Nat), Fail} Nat
  | 0 => 0
  | Succ n =>
    St.modify (s => s.push n)
    if n > limit then Fail.fail "limit" else 1 + pushesDeep limit n

def main(): {IO} () :=
  let n := hide 3000
  let r1 := St.runEager (Array.replicate 1 0) (() => pushes n)
  IO.print "closed ${r1.fst.size}"
  let r3 := Fail.toResult (() => St.runEager (Array.replicate 1 0) (() => pushesDeep n n))
  IO.print "deep ${r3.map (p => p.fst.size)}"
  let r4 := Fail.toResult (() => St.runEager (Array.replicate 1 0) (() => pushesDeep 10 n))
  IO.print "failing ${r4.map (p => p.fst.size)}"
