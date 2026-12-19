namespace Pb

import Std (Array, Fail, List, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

def bump (arr: Array Nat) (by: Nat): Nat → Array Nat
  | 0 => arr
  | Succ n => bump (arr.set n (arr.getOr n 0 + by)) by n

def sumArr (arr: Array Nat): Nat := List.sum arr.toList

-- B1: a failure after the change; the caller keeps the array and retries.
def risky (arr: Array Nat) (limit: Nat): Nat → {Fail} Array Nat
  | 0 => arr
  | Succ n =>
    let arr2 := arr.set n (arr.getOr n 0 + 5)
    if sumArr arr2 > limit then Fail.fail "big ${sumArr arr2}" else risky arr2 limit n

def b1 (n: Nat): List Nat :=
  let arr := Array.replicate n 1
  let first := match Fail.toResult (() => risky arr 9 n) with
    | Ok a => sumArr a
    | Err m => 1000 + Text.length m
  let second := match Fail.toResult (() => risky arr 100 n) with
    | Ok a => sumArr a
    | Err m => 1000 + Text.length m
  [first, second, sumArr arr]

-- B2: the retry is the array's last use.
def attempt (arr: Array Nat) (n: Nat): Nat → {Fail} Nat
  | 0 => Fail.fail "out of tries"
  | Succ tries =>
    match Fail.toResult (() => risky arr (9 + 6 * (3 - tries)) n) with
      | Ok a => sumArr a * 10 + tries
      | Err m => attempt arr n tries

def b2 (n: Nat): Result Nat Text := Fail.toResult (() => attempt (Array.replicate n 1) n 3)

-- B3: a record taken apart before a condition that changes a field and may fail.
type Deque = { left: Array Nat, right: Array Nat }

def cond (d: Deque) (limit: Nat): Nat → {Fail} Nat
  | 0 => if (d.left.push 1).size > limit then d.right.size else Fail.fail "short ${d.left.size}"
  | Succ n => cond d limit n

def b3 (n: Nat): List Nat :=
  let d: Deque := { left = Array.replicate n 1, right = Array.replicate (n + 2) 1 }
  let first := Fail.orElse 99 (() => cond d 5 n)
  let second := Fail.orElse 99 (() => cond d 2 n)
  [first, second, d.left.size, d.right.size]

-- The same, pure, with the record lent by the caller.
def condPure (d: Deque) (limit: Nat): Nat → Nat
  | 0 => if (d.left.push 1).size > limit then d.right.size else d.left.size + 50
  | Succ n => condPure d limit n

def b3pure (n: Nat): List Nat :=
  let d: Deque := { left = Array.replicate n 1, right = Array.replicate (n + 2) 1 }
  let first := condPure d 5 n
  let second := condPure d 2 n
  [first, second, d.left.size, d.right.size]

-- B4: the state handler holds the array the body got from it and changes.
def b4body (n: Nat): {State (Array Nat)} Nat :=
  let a := State.get ()
  let a2 := bump a 5 n
  let b := State.get ()
  State.put (bump b 1 n)
  let c := State.get ()
  sumArr a2 * 10000 + sumArr b * 100 + sumArr c

def b4 (n: Nat): Pair (Array Nat) Nat := State.run (Array.replicate n 1) (() => b4body n)

def b4loop: Nat → {State (Array Nat)} Nat
  | 0 => 0
  | Succ n =>
    let a := State.get ()
    let a2 := a.set n 7
    State.modify (s => s.set n (s.getOr n 0 + 2))
    let rest := b4loop n
    let b := State.get ()
    rest + sumArr a2 * 100 + sumArr a + b.getOr n 0

def b4rec (n: Nat): Pair (Array Nat) Nat := State.run (Array.replicate n 1) (() => b4loop n)

-- B5: a state handler with a clause that never resumes, at the closed row.
ability Cells where
  bumpAt: Nat → {Cells} ()
  total: () → {Cells} Nat
  peek: Nat → {Cells} Nat
  bail: Nat → {Cells} Nat

def Cells.run (init: Array Nat) (prog: () → {Cells} Nat): Nat :=
  let go: Array Nat → Nat :=
    handle prog() with
      | return x => st => x + 1000 * sumArr st
      | Cells.bumpAt i, k => st => k () (st.set i (st.getOr i 0 + 1))
      | Cells.total u, k => st => k (sumArr st) st
      | Cells.peek i, k => st => k (st.getOr i 0) st
      | Cells.bail code, k => st => code + 1000000 * sumArr st
  go init

def reader: Nat → {Cells} Nat
  | 0 => 0
  | Succ n => Cells.peek n + reader n

def writer (limit: Nat): Nat → {Cells} Nat
  | 0 => Cells.total ()
  | Succ n =>
    Cells.bumpAt n
    let before := reader (Succ n)
    Cells.bumpAt n
    let r := writer limit n
    if r > limit then Cells.bail r else r + before

def guarded (n: Nat): {Cells} Nat :=
  let r := Fail.toResult (() =>
    Cells.bumpAt 0
    if Cells.peek 0 > n then Fail.fail "over" else writer 500 n)
  match r with
    | Ok v => v
    | Err m => Cells.total () + 77

def b5 (n: Nat): List Nat :=
  let init := Array.replicate n 1
  [
    Cells.run init (() => writer 500 n),
    Cells.run init (() => writer 12 n),
    Cells.run init (() => guarded n),
    Cells.run (bump init 4 n) (() => guarded n),
    sumArr init
  ]

-- B6: callbacks under the state handler (direct entries), each keeping a version.
def b6 (n: Nat): Pair (Array Nat) (List Nat) := State.run (Array.replicate n 1) (() =>
  List.map [hide 0, hide 1, hide 2, hide 1] (i =>
    let old := State.get ()
    State.modify (s => s.set i (s.getOr i 0 + 10))
    let new := State.get ()
    sumArr old * 100 + sumArr (new.set i 0)))

def main(): {IO} () :=
  let n := hide 3
  IO.print "b1 ${b1 n}"
  IO.print "b2 ${b2 n}"
  IO.print "b3 ${b3 n}"
  IO.print "b3pure ${b3pure n}"
  let r := b4 n
  IO.print "b4 ${r.fst.toList} ${r.snd}"
  let r2 := b4rec n
  IO.print "b4rec ${r2.fst.toList} ${r2.snd}"
  IO.print "b5 ${b5 n}"
  let r3 := b6 n
  IO.print "b6 ${r3.fst.toList} ${r3.snd}"
