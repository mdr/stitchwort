namespace Pc

import Std (Array, Fail, List, Nat, Result, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

def sumArr (arr: Array Nat): Nat := List.sum arr.toList

ability Tally where
  tick: Nat → {Tally} Nat
  both: Nat → {Tally} Nat
  many: Nat → {Tally} Nat
  stop: () → {Tally} Nat
  mixed: Nat → {Tally} Nat

def resumeAll (k: Nat → Array Nat → {e} List Nat) (s: Array Nat): Nat → {e} List Nat
  | 0 => []
  | Succ n => resumeAll k s n ++ k n (s.set n (100 + n))

-- A state handler at the closed row whose state is an array each clause changes.
def Tally.run (prog: () → {Tally} List Nat): Array Nat → List Nat :=
  handle prog() with
    | return x => s => x ++ [sumArr s]
    | Tally.tick i, k => s => k (s.getOr i 0) (s.set i (s.getOr i 0 + 1))
    | Tally.stop u, k => s => [sumArr s]
    | Tally.both i, k => s => k 1 (s.set i 50) ++ k 2 (s.set i 70)
    | Tally.many n, k => s => resumeAll (i => t => k i t) s n
    | Tally.mixed i, k => s => if s.getOr i 0 == 1 then [7] ++ k 0 (s.set i 9) else k 5 (s.set i 3)

-- The same handler with an ability outside: not a state loop, lazy resumption.
def Tally.runIn (init: Array Nat) (prog: () → {Tally | e} List Nat): {e} List Nat :=
  let run: Array Nat → {e} List Nat :=
    handle prog() with
      | return x => s => x ++ [sumArr s]
      | Tally.tick i, k => s => k (s.getOr i 0) (s.set i (s.getOr i 0 + 1))
      | Tally.stop u, k => s => [sumArr s]
      | Tally.both i, k => s => k 1 (s.set i 50) ++ k 2 (s.set i 70)
      | Tally.many n, k => s => resumeAll (i => t => k i t) s n
      | Tally.mixed i, k => s => if s.getOr i 0 == 1 then [7] ++ k 0 (s.set i 9) else k 5 (s.set i 3)
  run init

-- One operation per code; `acc` is the body's own array, changed after each.
def walk (acc: Array Nat): List Nat → {Tally} List Nat
  | [] => [sumArr acc, acc.size]
  | [code, ..rest] =>
    let got :=
      if code == 0 then Tally.tick 0
      else if code == 1 then Tally.both 1
      else if code == 2 then Tally.many 2
      else if code == 3 then Tally.mixed 2
      else if code == 4 then Tally.stop ()
      else Tally.tick 1
    let acc2 := (acc.set 0 (acc.getOr 0 0 + got)).push code
    walk acc2 rest

def runs (codes: List Nat) (n: Nat): List Nat :=
  Tally.run (() => walk (Array.replicate 1 0) codes) (Array.replicate n 1)

def runsIn (codes: List Nat) (n: Nat): Result (List Nat) Text :=
  Fail.toResult (() => Tally.runIn (Array.replicate n 1) (() => walk (Array.replicate 1 0) codes))

def main(): {IO} () :=
  let n := hide 3
  IO.print "c1 ${runs [hide 0, 5, 0] n}"
  IO.print "c2 ${runs [hide 1, 0, 5] n}"
  IO.print "c3 ${runs [hide 0, 1, 1, 0] n}"
  IO.print "c4 ${runs [hide 2, 0, 3, 5] n}"
  IO.print "c5 ${runs [hide 3, 1, 3, 2, 0] n}"
  IO.print "c6 ${runs [hide 1, 2, 4] n}"
  IO.print "c7 ${runs [hide 0, 0, 3, 3, 1, 5] n}"
  IO.print "d1 ${runsIn [hide 0, 5, 0] n}"
  IO.print "d3 ${runsIn [hide 0, 1, 1, 0] n}"
  IO.print "d4 ${runsIn [hide 2, 0, 3, 5] n}"
  IO.print "d5 ${runsIn [hide 3, 1, 3, 2, 0] n}"
  IO.print "d7 ${runsIn [hide 0, 0, 3, 3, 1, 5] n}"
