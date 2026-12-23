-- Lean's unionfind benchmark (tests/compile_bench/unionfind.lean): make N
-- nodes, merge each with the node 50000, 10000, 5000 and 1000 places on, and
-- count the nodes that aren't their own root. The argument is N (default
-- 400000).
--
-- The nodes live in a `State`, and a failure is `Fail`, as Lean's program
-- uses a state-and-exception monad. The finds compress paths.
import Std (Array, Fail, IO, Nat, State)

--| A node's parent, and its rank while it is a root.
type NodeData = { parent: Nat, rank: Nat }

--| The number of nodes.
def capacity (): {State (Array NodeData)} Nat := (State.get ()).size

--| The root of `n`, pointing every node on the way at it. `fuel` bounds the
--| length of the path.
def findEntryAux: Nat → Nat → {State (Array NodeData), Fail} NodeData
  | Zero, _ => Fail.fail "out of fuel"
  | Succ fuel, n =>
    let entry := Fail.need ((State.get ()).get n) "invalid Node"
    if entry.parent == n then entry
    else
      let root := findEntryAux fuel entry.parent
      State.modify (nodes => nodes.set n root)
      root

def findEntry (n: Nat): {State (Array NodeData), Fail} NodeData := findEntryAux (capacity ()) n

def find (n: Nat): {State (Array NodeData), Fail} Nat := (findEntry n).parent

--| Adds a node that is its own root.
def mk (): {State (Array NodeData)} () :=
  let n := capacity ()
  State.modify (nodes => nodes.push { parent = n, rank = 1 })

--| Merges the sets of `first` and `second`, the lower rank under the higher.
def union (first second: Nat): {State (Array NodeData), Fail} () :=
  let a := findEntry first
  let b := findEntry second
  if a.parent != b.parent then
    State.modify (nodes =>
      if a.rank < b.rank then nodes.set a.parent { parent = b.parent, rank = 0 }
      else if a.rank == b.rank then
        nodes.set a.parent { parent = b.parent, rank = 0 } |> .set b.parent { b | rank = b.rank + 1 }
      else nodes.set b.parent { parent = a.parent, rank = 0 })
  else ()

def mkNodes: Nat → {State (Array NodeData)} ()
  | Zero => ()
  | Succ rest =>
    mk ()
    mkNodes rest

def mergePackAux: Nat → Nat → Nat → {State (Array NodeData), Fail} ()
  | Zero, _, _ => ()
  | Succ fuel, n, distance =>
    if n + distance < capacity () then
      union n (n + distance)
      mergePackAux fuel (n + 1) distance
    else ()

def mergePack (distance: Nat): {State (Array NodeData), Fail} () := mergePackAux (capacity ()) 0 distance

--| The nodes from `n` on that aren't their own root, added to `count`.
def numEqsAux: Nat → Nat → Nat → {State (Array NodeData), Fail} Nat
  | Zero, _, count => count
  | Succ fuel, n, count =>
    if n < capacity () then
      let root := find n
      numEqsAux fuel (n + 1) (if n == root then count else count + 1)
    else count

def numEqs (): {State (Array NodeData), Fail} Nat := numEqsAux (capacity ()) 0 0

def run (n: Nat): {State (Array NodeData), Fail} Nat :=
  if n < 2 then Fail.fail "input must be greater than 1"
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
  match Fail.toResult (() => State.eval (Array.empty: Array NodeData) (() => run n)) with
    | Ok count => IO.print "ok ${count}"
    | Err message =>
      IO.print "Error : ${message}"
      Fail.fail message
