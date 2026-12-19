namespace Pe

import Std (Array, Fail, List, Map, Nat, Result, State, Text)

def hide: Nat → Nat
  | 0 => 0
  | Succ n => Succ (hide n)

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

def count: Nat → List Nat
  | 0 => []
  | Succ n => [n, ..count n]

-- Rebuilds every cell: in place when the list is unshared.
def incAll (by: Nat): List Nat → List Nat
  | [] => []
  | [x, ..rest] => [x + by, ..incAll by rest]

type Point = { x: Nat, y: Nat, label: Text }

def Point.shift (p: Point) (by: Nat): Nat → Point
  | 0 => p
  | Succ n => Point.shift ({ p | x = p.x + by, y = p.y + n }) by n

-- E1: cells, a record and a map made before a pick, rebuilt after it.
def e1 (n: Nat): {Pick} Nat :=
  let xs := count n
  let p: Point := { x = 1, y = 2, label = "p" }
  let m: Map Nat Nat := Map.empty |> .insert 1 10 |> .insert 2 20 |> .insert 3 30 |> .insert 4 40
  let i := Pick.pick 3
  let ys := incAll (i + 1) xs
  let p2 := p.shift (i + 1) n
  let m2 := m.insert (i + 2) 1 |> .insert 9 i
  let j := Pick.pick 2
  let zs := incAll (10 * (j + 1)) ys
  let p3 := p2.shift (10 * (j + 1)) n
  let m3 := m2.insert (j + 3) 2 |> .insert 0 j
  List.sum zs + 1000 * (p3.x + p3.y) + 100000 * List.sum (m3.toList.map (kv => kv.fst + kv.snd))

-- E2: an effectful rebuild: each cell is taken apart, an operation is
-- performed, and the cell is rebuilt, under a state handler (closed row,
-- and inside a multishot handler).
def stamp: List Nat → {State Nat, Pick} List Nat
  | [] => []
  | [x, ..rest] =>
    let s := State.get ()
    State.put (s + x)
    let extra := if x == 1 then Pick.pick 2 else 0
    [x + s + extra, ..stamp rest]

def stampOnly: List Nat → {State Nat} List Nat
  | [] => []
  | [x, ..rest] =>
    let s := State.get ()
    State.put (s + x)
    [x + s, ..stampOnly rest]

def e2 (n: Nat): List Nat := Pick.all (() =>
  let r := State.run 5 (() => stamp (count n))
  r.fst * 1000 + List.sum r.snd)

def e3 (n: Nat): Pair Nat (List Nat) :=
  let xs := count n
  let r := State.run 5 (() => stampOnly xs)
  (r.fst + List.sum xs, r.snd)

def e4 (n: Nat): Pair Nat (List Nat) := State.run 7 (() => Pick.all (() => List.sum (stamp (count n))))

def main(): {IO} () :=
  let n := hide 4
  IO.print "e1 ${Pick.all (() => e1 n)}"
  IO.print "e2 ${e2 n}"
  let r := e3 n
  IO.print "e3 ${r.fst} ${r.snd}"
  let r4 := e4 n
  IO.print "e4 ${r4.fst} ${r4.snd}"
