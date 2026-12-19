namespace Pg

import Std (Array, Fail, List, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

ability Ask where
  ask: Nat → {Ask} Nat

-- Resumes once, not in tail position, so no loop and no twin.
def Ask.sum (prog: () → {Ask | e} Nat): {e} Nat :=
  handle prog() with
    | return x => x
    | Ask.ask n, k => 1 + k n

-- Resumes once in tail position.
def Ask.echo (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Ask.ask n, k => k n

-- An array local kept across an operation, pushed after it.
def askLoop (acc: Array Nat): Nat → {Ask} Nat
  | 0 => acc.size
  | Succ n =>
    let got := Ask.ask n
    askLoop (acc.push got) n

def failLoop (limit: Nat) (acc: Array Nat): Nat → {Fail} Nat
  | 0 => acc.size
  | Succ n =>
    (if n > limit then Fail.fail "limit" else ())
    failLoop limit (acc.push n) n

def stateLoop (acc: Array Nat): Nat → {State Nat} Nat
  | 0 => acc.size
  | Succ n =>
    State.modify (s => s + 1)
    stateLoop (acc.push n) n

def stateFailLoop (limit: Nat) (acc: Array Nat): Nat → {State Nat, Fail} Nat
  | 0 => acc.size
  | Succ n =>
    State.modify (s => s + 1)
    if n > limit then Fail.fail "limit" else stateFailLoop limit (acc.push n) n

def printLoop (acc: Array Nat): Nat → {IO} Nat
  | 0 => acc.size
  | Succ n =>
    (if n == 7 then IO.print "seven" else ())
    printLoop (acc.push n) n

def main(): {IO} () :=
  let n := hide 2000
  let which := hide WHICH
  if which == 1 then IO.print "g1 askSum ${Ask.sum (() => askLoop (Array.replicate 1 0) n)}"
  else if which == 2 then IO.print "g2 askEcho ${Ask.echo (() => askLoop (Array.replicate 1 0) n)}"
  else if which == 3 then
    let r := Fail.toResult (() => failLoop (n + 1) (Array.replicate 1 0) n)
    IO.print "g3 fail ${r}"
  else if which == 4 then IO.print "g4 state ${(State.run 0 (() => stateLoop (Array.replicate 1 0) n)).snd}"
  else if which == 5 then
    let r := Fail.toResult (() => State.run 0 (() => stateFailLoop n (Array.replicate 1 0) n))
    IO.print "g5 stateFail ${r.map (p => p.snd)}"
  else if which == 6 then
    let r := printLoop (Array.replicate 1 0) n
    IO.print "g6 print ${r}"
  else if which == 7 then
    let r := Fail.toResult (() => Ask.sum (() => askLoop (Array.replicate 1 0) n))
    IO.print "g7 askSum under Fail ${r}"
  else
    let r := Fail.toResult (() => Ask.echo (() => askLoop (Array.replicate 1 0) n))
    IO.print "g8 askEcho under Fail ${r}"
