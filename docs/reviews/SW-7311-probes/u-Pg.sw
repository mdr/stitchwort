namespace Pg

import Std (Array, Fail, List, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

ability Ask where
  ask: Nat → {Ask} Nat

def Ask.sum (prog: () → {Ask | e} Nat): {e} Nat :=
  handle prog() with
    | return x => x
    | Ask.ask n, k => 1 + k n

def Ask.echo (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Ask.ask n, k => k n

-- The continuation after each operation only passes its captures on in a
-- tail call, so its frame (and the closure, if nothing else holds it) is
-- gone before the push runs at the top of the next call: no copies here
-- means the continuation was unique when it was called.
def askLoop (acc: Array Nat) (got: Nat): Nat → {Ask} Nat
  | 0 => acc.size
  | Succ n =>
    let acc2 := acc.push got
    let next := Ask.ask n
    askLoop acc2 next n

def stateLoop (acc: Array Nat) (got: Nat): Nat → {State Nat} Nat
  | 0 => acc.size
  | Succ n =>
    let acc2 := acc.push got
    let next := State.get ()
    stateLoop acc2 next n

def stateFailLoop (limit: Nat) (acc: Array Nat) (got: Nat): Nat → {State Nat, Fail} Nat
  | 0 => acc.size
  | Succ n =>
    let acc2 := acc.push got
    let next := State.get ()
    if n > limit then Fail.fail "limit" else stateFailLoop limit acc2 next n

def printLoop (acc: Array Nat) (got: Nat): Nat → {IO} Nat
  | 0 => acc.size
  | Succ n =>
    let acc2 := acc.push got
    IO.print "p"
    printLoop acc2 n n

-- As g6 of the first probe, but printing every turn, the push after it.
def printAfter (acc: Array Nat): Nat → {IO} Nat
  | 0 => acc.size
  | Succ n =>
    IO.print "p"
    printAfter (acc.push n) n

def main(): {IO} () :=
  let n := hide 2000
  let which := hide WHICH
  let start := Array.replicate 1 0
  if which == 1 then IO.print "u1 askSum ${Ask.sum (() => askLoop start 0 n)}"
  else if which == 2 then IO.print "u2 askEcho ${Ask.echo (() => askLoop start 0 n)}"
  else if which == 3 then
    let r := Fail.toResult (() => Ask.echo (() => askLoop start 0 n))
    IO.print "u3 askEcho under Fail ${r}"
  else if which == 4 then IO.print "u4 state ${(State.run 0 (() => stateLoop start 0 n)).snd}"
  else if which == 5 then
    let r := Fail.toResult (() => State.run 0 (() => stateFailLoop n start 0 n))
    IO.print "u5 stateFail ${r.map (p => p.snd)}"
  else if which == 6 then
    let r := printLoop start 0 n
    IO.print "u6 print ${r}"
  else if which == 7 then
    let r := printAfter start n
    IO.print "u7 printAfter ${r}"
  else
    let r := Fail.toResult (() => Ask.sum (() => askLoop start 0 n))
    IO.print "u8 askSum under Fail ${r}"
