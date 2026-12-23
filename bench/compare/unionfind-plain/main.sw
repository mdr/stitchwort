-- The plain twin of `unionfind`: the same union-find with the array of nodes
-- passed in and returned, and failure as a `Result`, so the two differ only by
-- the abilities. Its Lean partner is `unionfind`'s (a state-and-exception
-- monad), which makes it a mixed pair.
import Std (Array, Fail, IO, Nat, Result)

--| A node's parent, and its rank while it is a root.
type NodeData = { parent: Nat, rank: Nat }

--| The root of `n`, and the nodes with every node on the way pointed at it.
--| `fuel` bounds the length of the path.
def findEntryAux (nodes: Array NodeData): Nat → Nat → Result (NodeData, Array NodeData) Text
  | Zero, _ => Err "out of fuel"
  | Succ fuel, n =>
    match nodes.get n with
      | None => Err "invalid Node"
      | Some entry =>
        if entry.parent == n then Ok (entry, nodes)
        else
          match findEntryAux nodes fuel entry.parent with
            | Err message => Err message
            | Ok (root, compressed) => Ok (root, compressed.set n root)

def findEntry (nodes: Array NodeData) (n: Nat): Result (NodeData, Array NodeData) Text :=
  findEntryAux nodes nodes.size n

--| Merges the sets of `first` and `second`, the lower rank under the higher.
def union (nodes: Array NodeData) (first second: Nat): Result (Array NodeData) Text := match findEntry nodes first with
  | Err message => Err message
  | Ok (a, afterFirst) =>
    match findEntry afterFirst second with
      | Err message => Err message
      | Ok (b, found) =>
        Ok
          (if a.parent == b.parent then found
           else if a.rank < b.rank then found.set a.parent { parent = b.parent, rank = 0 }
           else if a.rank == b.rank then
             found.set a.parent { parent = b.parent, rank = 0 } |> .set b.parent { b | rank = b.rank + 1 }
           else found.set b.parent { parent = a.parent, rank = 0 })

--| Adds `count` nodes that are each their own root.
def mkNodes (nodes: Array NodeData): Nat → Array NodeData
  | Zero => nodes
  | Succ rest =>
    let n := nodes.size
    mkNodes (nodes.push { parent = n, rank = 1 }) rest

def mergePackAux (nodes: Array NodeData): Nat → Nat → Nat → Result (Array NodeData) Text
  | Zero, _, _ => Ok nodes
  | Succ fuel, n, distance =>
    if n + distance < nodes.size then
      match union nodes n (n + distance) with
        | Err message => Err message
        | Ok merged => mergePackAux merged fuel (n + 1) distance
    else Ok nodes

def mergePack (nodes: Array NodeData) (distance: Nat): Result (Array NodeData) Text :=
  mergePackAux nodes nodes.size 0 distance

--| The nodes from `n` on that aren't their own root, added to `count`.
def numEqsAux (nodes: Array NodeData): Nat → Nat → Nat → Result Nat Text
  | Zero, _, count => Ok count
  | Succ fuel, n, count =>
    if n < nodes.size then
      match findEntry nodes n with
        | Err message => Err message
        | Ok (root, compressed) => numEqsAux compressed fuel (n + 1) (if n == root.parent then count else count + 1)
    else Ok count

def mergeAll (nodes: Array NodeData): List Nat → Result (Array NodeData) Text
  | [] => Ok nodes
  | [distance, ..rest] =>
    match mergePack nodes distance with
      | Err message => Err message
      | Ok merged => mergeAll merged rest

def run (n: Nat): Result Nat Text :=
  if n < 2 then Err "input must be greater than 1"
  else
    match mergeAll (mkNodes Array.empty n) [50000, 10000, 5000, 1000] with
      | Err message => Err message
      | Ok nodes => numEqsAux nodes nodes.size 0 0

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [] => 400000
    | [text] => Fail.need text.toNat "expected no arguments, or a size"
    | _ => Fail.fail "expected no arguments, or a size"
  match run n with
    | Ok count => IO.print "ok ${count}"
    | Err message =>
      IO.print "Error : ${message}"
      Fail.fail message
