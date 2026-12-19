namespace Pq

import Std (Array, Fail, List, Nat, Result, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

ability St (s: Type) where
  get: () → {St s} s
  put: s → {St s} ()
  modify: (s → s) → {St s} ()

-- The new state is made in the clause, before the resumption is bound.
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

def pushesFail (limit: Nat): Nat → {St (Array Nat), Fail} Nat
  | 0 => 0
  | Succ n =>
    St.modify (s => s.push n)
    if n > limit then Fail.fail "limit" else pushesFail limit n

def main(): {IO} () :=
  let n := hide 3000
  let r2 := Fail.toResult (() => St.runEager (Array.replicate 1 0) (() => pushesFail n n))
  IO.print "q1 ${r2.map (p => p.fst.size)}"
