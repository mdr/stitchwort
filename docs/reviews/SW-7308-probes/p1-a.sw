namespace Pa

import Std (Array, Fail, List, Nat, Result, State, Text)

ability Pick where
  pick: Nat → {Pick} Nat

def resumeEach (k: Nat → {e} List Nat): Nat → {e} List Nat
  | 0 => []
  | Succ n =>
    let before := resumeEach k n
    let after := k n
    List.append before after

def Pick.all (prog: () → {Pick | e} Nat): {e} List Nat :=
  handle prog() with
    | return x => [x]
    | Pick.pick count, k => resumeEach k count

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

def bump (arr: Array Nat) (by: Nat): Nat → Array Nat
  | 0 => arr
  | Succ n => bump (arr.set n (arr.getOr n 0 + by)) by n

def sumArr (arr: Array Nat): Nat := List.sum arr.toList

-- A1: an array made before a pick, changed after it, twice.
def a1 (n: Nat): {Pick} Nat :=
  let arr := Array.replicate n 1
  let i := Pick.pick 3
  let arr2 := bump arr (i + 1) n
  let j := Pick.pick 2
  let arr3 := bump arr2 (10 * (j + 1)) n
  sumArr arr3

type Box = { cells: Array Nat, tag: Nat }

def Box.bump (b: Box) (by: Nat): Nat → Box
  | 0 => b
  | Succ n => Box.bump ({ b | cells = b.cells.set n (b.cells.getOr n 0 + by), tag = b.tag + 1 }) by n

-- A2: the same through a record field.
def a2 (n: Nat): {Pick} Nat :=
  let box: Box := { cells = Array.replicate n 1, tag = 0 }
  let i := Pick.pick 3
  let box2 := box.bump (i + 1) n
  let j := Pick.pick 2
  let box3 := box2.bump (10 * (j + 1)) n
  sumArr box3.cells * 100 + box3.tag

-- A3: a state handler inside the multishot handler; the state is an array.
def a3body (n: Nat): {State (Array Nat), Pick} Nat :=
  State.modify (a => bump a 1 n)
  let i := Pick.pick 3
  State.modify (a => bump a (i + 1) n)
  let j := Pick.pick 2
  State.modify (a => bump a (10 * (j + 1)) n)
  sumArr (State.get ())

def a3 (n: Nat): List Nat := Pick.all (() => State.eval (Array.replicate n 1) (() => a3body n))

-- A4: the state handler outside: one array threads through every branch.
def a4 (n: Nat): Pair (Array Nat) (List Nat) := State.run (Array.replicate n 1) (() => Pick.all (() => a3body n))

-- A5: Array.modify with a multishot callback.
def a5 (n: Nat): {Pick} Nat :=
  let arr := Array.replicate n 1
  let arr2 := arr.modify 0 (x => x + Pick.pick 3)
  let arr3 := arr2.modify 1 (x => x + 10 * Pick.pick 2)
  sumArr arr3 * 100 + arr3.getOr 0 0

-- A6: a text built before a pick, appended after it.
def grow (t piece: Text): Nat → Text
  | 0 => t
  | Succ n => grow (t ++ piece) piece n

def a6 (n: Nat): {Pick} Nat :=
  let t := grow "a" "b" n
  let i := Pick.pick 3
  let t2 := grow t "c" (i + 1)
  let j := Pick.pick 2
  let t3 := grow t2 "d" (j + 1)
  Text.length t3 * 100 + Text.length t2

-- A7: a closure owning the array, called for each element.
def a7 (n: Nat): List Nat :=
  let arr := Array.replicate n 1
  let f: Nat → Nat := i => sumArr (bump arr i n)
  List.map [hide 1, hide 2, hide 3] f

def main(): {IO} () :=
  let n := hide 3
  IO.print "a1 ${Pick.all (() => a1 n)}"
  IO.print "a2 ${Pick.all (() => a2 n)}"
  IO.print "a3 ${a3 n}"
  let r := a4 n
  IO.print "a4 ${r.fst.toList} ${r.snd}"
  IO.print "a5 ${Pick.all (() => a5 n)}"
  IO.print "a6 ${Pick.all (() => a6 n)}"
  IO.print "a7 ${a7 n}"
