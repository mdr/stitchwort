-- unionfind with `State` and `Fail` as one ability handled at a closed row:
-- what handler removal makes today when it can see both handlers as one.
import Std (Array, Empty, Fail, IO, Nat, Result)

type NodeData = { parent: Nat, rank: Nat }

ability UF where
  get: () → {UF} Array NodeData
  modify: (Array NodeData → Array NodeData) → {UF} ()
  halt: Text → {UF} Empty

def evalUF (prog: () → {UF} Nat): Result Nat Text :=
  let go: Array NodeData → Result Nat Text :=
    handle prog() with
      | return x => st => Ok x
      | UF.get u, k => st => k st st
      | UF.modify f, k => st =>
        let next := f st
        k () next
      | UF.halt message, k => st => Err message
  go Array.empty

def stop (message: Text): {UF} a := Empty.absurd (UF.halt message)

def capacity (): {UF} Nat := (UF.get ()).size

def findEntryAux: Nat → Nat → {UF} NodeData
  | Zero, _ => stop "out of fuel"
  | Succ fuel, n =>
    let entry := match (UF.get ()).get n with
      | Some found => found
      | None => stop "invalid Node"
    if entry.parent == n then entry
    else
      let root := findEntryAux fuel entry.parent
      UF.modify (nodes => nodes.set n root)
      root

def findEntry (n: Nat): {UF} NodeData := findEntryAux (capacity ()) n

def find (n: Nat): {UF} Nat := (findEntry n).parent

def mk (): {UF} () :=
  let n := capacity ()
  UF.modify (nodes => nodes.push { parent = n, rank = 1 })

def union (first second: Nat): {UF} () :=
  let a := findEntry first
  let b := findEntry second
  if a.parent != b.parent then
    UF.modify (nodes =>
      if a.rank < b.rank then nodes.set a.parent { parent = b.parent, rank = 0 }
      else if a.rank == b.rank then
        nodes.set a.parent { parent = b.parent, rank = 0 } |> .set b.parent { b | rank = b.rank + 1 }
      else nodes.set b.parent { parent = a.parent, rank = 0 })
  else ()

def mkNodes: Nat → {UF} ()
  | Zero => ()
  | Succ rest =>
    mk ()
    mkNodes rest

def mergePackAux: Nat → Nat → Nat → {UF} ()
  | Zero, _, _ => ()
  | Succ fuel, n, distance =>
    if n + distance < capacity () then
      union n (n + distance)
      mergePackAux fuel (n + 1) distance
    else ()

def mergePack (distance: Nat): {UF} () := mergePackAux (capacity ()) 0 distance

def numEqsAux: Nat → Nat → Nat → {UF} Nat
  | Zero, _, count => count
  | Succ fuel, n, count =>
    if n < capacity () then
      let root := find n
      numEqsAux fuel (n + 1) (if n == root then count else count + 1)
    else count

def numEqs (): {UF} Nat := numEqsAux (capacity ()) 0 0

def run (n: Nat): {UF} Nat :=
  if n < 2 then stop "input must be greater than 1"
  else
    mkNodes n
    mergePack 50000
    mergePack 10000
    mergePack 5000
    mergePack 1000
    numEqs ()

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [] => 400000
    | [text] => Fail.need text.toNat "expected no arguments, or a size"
    | _ => Fail.fail "expected no arguments, or a size"
  match evalUF (() => run n) with
    | Ok count => IO.print "ok ${count}"
    | Err message =>
      IO.print "Error : ${message}"
      Fail.fail message
