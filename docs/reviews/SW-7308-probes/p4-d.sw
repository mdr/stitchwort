namespace Pd

import Std (Array, Empty, Fail, List, Nat, Result, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

def sumArr (arr: Array Nat): Nat := List.sum arr.toList

ability Pick where
  pick: Nat → {Pick} Nat

def resumeEach (k: Nat → {e} List Nat): Nat → {e} List Nat
  | 0 => []
  | Succ n =>
    let before := resumeEach k n
    let after := k n
    List.append before after

-- A multishot handler over a computation that also loops (`Partial`) and prints.
def Pick.allP (prog: () → {Pick, Partial | e} Nat): {Partial | e} List Nat :=
  handle prog() with
    | return x => [x]
    | Pick.pick count, k => resumeEach k count

-- Loops until the array's sum passes `limit`, picking as it goes; the array
-- is the loop's own and is changed at every turn.
def climb (arr: Array Nat) (limit turn: Nat): {Pick, Partial} Nat :=
  if sumArr arr > limit then sumArr arr * 100 + turn
  else
    let i :=
      if turn == 1 then Pick.pick 3
      else if turn == 3 then Pick.pick 2
      else 0
    let at := turn % arr.size
    climb (arr.set at (arr.getOr at 0 + i + 2)) limit (turn + 1)

def climbLoud (arr: Array Nat) (limit turn: Nat): {Pick, IO, Partial} Nat :=
  if sumArr arr > limit then sumArr arr * 100 + turn
  else
    let i :=
      if turn == 1 then Pick.pick 3
      else if turn == 3 then Pick.pick 2
      else 0
    let at := turn % arr.size
    let arr2 := arr.set at (arr.getOr at 0 + i + 2)
    IO.print "  turn ${turn} pick ${i} sum ${sumArr arr2}"
    climbLoud arr2 limit (turn + 1)

-- A failure caught around a loop that changes its array, then a retry with
-- the same array.
def strain (arr: Array Nat) (limit turn: Nat): {Fail, Partial} Array Nat :=
  if turn > 6 then arr
  else
    let at := turn % arr.size
    let arr2 := arr.set at (arr.getOr at 0 + turn)
    if sumArr arr2 > limit then Empty.absurd (Fail.stop "over at ${turn}") else strain arr2 limit (turn + 1)

def strained (arr: Array Nat) (limit: Nat): {Partial} Result Nat Text :=
  handle strain arr limit 0 with
    | return x => Ok (sumArr x)
    | Fail.stop msg, k => Err msg

-- A state handler over a loop: the state is an array the clause changes.
ability Cells where
  bumpAt: Nat → {Cells} Nat

def Cells.runP (init: Array Nat) (prog: () → {Cells, Partial | e} a): {Partial | e} Pair (Array Nat) a :=
  let run: Array Nat → {Partial | e} Pair (Array Nat) a :=
    handle prog() with
      | return result => st => (st, result)
      | Cells.bumpAt i, resume => st =>
        let next := st.set i (st.getOr i 0 + 1)
        resume (sumArr next) next
  run init

def fill (limit turn: Nat): {Cells, Partial} Nat :=
  let total := Cells.bumpAt (turn % 3)
  if total > limit then turn else fill limit (turn + 1)

def fillPick (limit turn: Nat): {Cells, Pick, Partial} Nat :=
  let step := if turn == 2 then Pick.pick 2 else 0
  let total := Cells.bumpAt ((turn + step) % 3)
  if total > limit then turn * 10 + step else fillPick limit (turn + 1)

def main(): {IO, Partial} () :=
  let n := hide 3
  IO.print "d1 ${Pick.allP (() => climb (Array.replicate n 1) 20 0)}"
  IO.print "d2 ${Pick.allP (() => climbLoud (Array.replicate n 1) 14 0)}"
  let arr := Array.replicate n 1
  IO.print "d3 ${strained arr 9} ${strained arr 100} ${sumArr arr}"
  let r := Cells.runP (Array.replicate n 1) (() => fill 12 0)
  IO.print "d4 ${r.fst.toList} ${r.snd}"
  let r2 := Pick.allP (() =>
    let inner := Cells.runP (Array.replicate n 1) (() => fillPick 9 0)
    sumArr inner.fst * 1000 + inner.snd)
  IO.print "d5 ${r2}"
  let r3 := Cells.runP (Array.replicate n 1) (() => Pick.allP (() => fillPick 9 0))
  IO.print "d6 ${r3.fst.toList} ${r3.snd}"
