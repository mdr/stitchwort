namespace Spec

import Std (Nat)

ability Counter where
  bump: Nat → {Counter} Nat

def loop (n: Nat) (f: Nat → {Counter} ()): {Counter} () := match n with
  | 0 => ()
  | Succ m =>
    f m
    loop m f

def loopBump (n: Nat): {Counter} () := match n with
  | 0 => ()
  | Succ m =>
    let _ := Counter.bump m
    loopBump m

def runCounter (program: () → {Counter} ()): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => state
      | Counter.bump by, k => state => k state (state + by)
  go 0

def generic(): {IO} () :=
  let total := runCounter (() =>
    loop 2000000 (x =>
      let _ := Counter.bump x
      ()))
  IO.print "${total}"

def special(): {IO} () :=
  let total := runCounter (() => loopBump 2000000)
  IO.print "${total}"

def empty(): {IO} () :=
  let total := runCounter (() => loopBump 1)
  IO.print "${total}"
