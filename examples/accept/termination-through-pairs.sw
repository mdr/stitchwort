-- Recursion on a part of a pair, or of a value that holds one: the accepted
-- programs nearest to the loops in soundness/termination-through-pairs.sw.
type Tree = | Leaf | Node (kids: (Tree, Tree))

type Wrapped = | Wrap (tree: Tree)

def size: Tree → Nat
  | Leaf => 0
  | Node (l, r) => Succ (size l + size r)

def leftDepth: Tree → Nat
  | Leaf => 0
  | Node (l, _) => Succ (leftDepth l)

def wrappedDepth (w: Wrapped): Nat := match w with | Wrap t => leftDepth t

-- A part passed on with the other argument growing.
def firstDepth (t: Tree) (n: Nat): Nat := match t with
  | Leaf => n
  | Node (l, _) => firstDepth l (Succ (Succ n))

-- The pair rebuilt round a smaller half needs a measure.
def total (p: (Nat, Nat)): Nat
    decreasing p.fst
:=
  match p with
    | (Succ a, b) => Succ (total (a, b))
    | (Zero, b) => b

test "the parts are counted" := size (Node (Node (Leaf, Leaf), Leaf)) = 2

test "a half that shrinks" := total (2, 3) = 5
