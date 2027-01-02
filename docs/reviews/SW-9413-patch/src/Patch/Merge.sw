-- Three-way merge: both sides' scripts walked together along the base.
namespace Patch
import Std (DecEq, List, Option)

--| What one stretch of the base became on each side.
type Chunk (a: Type) = { base: List a, mine: List a, theirs: List a }

type Piece (a: Type) = | Settled (items: List a) | Conflict (chunk: Chunk a)

--| A side that didn't change the stretch gives way to the other.
def Chunk.settle [auto eq: DecEq a] (chunk: Chunk a): Piece a :=
  if chunk.mine = chunk.base then Settled chunk.theirs
  else if chunk.theirs = chunk.base then Settled chunk.mine
  else if chunk.mine = chunk.theirs then Settled chunk.mine
  else Conflict chunk

--| The merge of the rest of the base: the chunk an edit before it would join,
--| then the pieces after that chunk.
type Walk (a: Type) = { open: Chunk a, pieces: List (Piece a) }

def Walk.closed [auto eq: DecEq a] (walk: Walk a): List (Piece a) := [walk.open.settle, ..walk.pieces]

--| Walks two scripts from the same base. A base item that both keep ends a
--| chunk. Scripts from different bases stop at the first difference in length.
def walkBoth [auto eq: DecEq a] (mine theirs: List (Edit a)): Walk a := match mine, theirs with
  | [Insert x, ..ms], ts =>
    let after := walkBoth ms ts
    { after | open = { after.open | mine = [x, ..after.open.mine] } }
  | ms, [Insert y, ..ts] =>
    let after := walkBoth ms ts
    { after | open = { after.open | theirs = [y, ..after.open.theirs] } }
  | [Keep x, ..ms], [Keep _, ..ts] =>
    { open = { base = [], mine = [], theirs = [] }, pieces = [Settled [x], ..(walkBoth ms ts).closed] }
  | [Keep x, ..ms], [Delete _, ..ts] =>
    let after := walkBoth ms ts
    { after | open = { after.open | base = [x, ..after.open.base], mine = [x, ..after.open.mine] } }
  | [Delete x, ..ms], [Keep _, ..ts] =>
    let after := walkBoth ms ts
    { after | open = { after.open | base = [x, ..after.open.base], theirs = [x, ..after.open.theirs] } }
  | [Delete x, ..ms], [Delete _, ..ts] =>
    let after := walkBoth ms ts
    { after | open = { after.open | base = [x, ..after.open.base] } }
  | _, _ => { open = { base = [], mine = [], theirs = [] }, pieces = [] }

def merge [auto eq: DecEq a] (base mine theirs: List a): List (Piece a) :=
  (walkBoth (diff base mine) (diff base theirs)).closed

--| The merged list, or `None` if there is a conflict.
def settled: List (Piece a) → Option (List a)
  | [] => Some []
  | [Settled items, ..rest] => (settled rest).map (after => items ++ after)
  | [Conflict _, .._] => None
