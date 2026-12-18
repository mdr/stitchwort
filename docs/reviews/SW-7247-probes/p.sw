namespace Probe

import Std (Empty, List, Nat)

ability Counter where
  bump: Nat → {Counter} Nat
  quit: () → {Counter} Empty

def sumUp (xs: List Nat) (total: Nat): {Counter} Nat := match xs with
  | [] => total
  | [x, ..rest] =>
    let seen := Counter.bump x
    if seen > 1000000 then Empty.absurd Counter.quit() else sumUp rest (total + seen)

def each (xs: List Nat) (f: Nat → {Counter} ()): {Counter} () := match xs with
  | [] => ()
  | [x, ..rest] =>
    f x
    each rest f

def runCounter (program: () → {Counter} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
      | Counter.quit u, k => state => 0
  go 0

def main(): {IO} () :=
  IO.print "${runCounter (() => sumUp [1, 2, 3] 0)}"
  let second := runCounter (() =>
    each [1, 2, 3] (x =>
      let _ := Counter.bump x
      ())
    7)
  IO.print "${second}"
