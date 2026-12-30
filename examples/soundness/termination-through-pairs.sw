-- expect-error: E-TERMINATION
-- Loops whose argument is a pair or holds one: the halves swapped, the pair
-- rebuilt, a part put back into the constructor it came from, and a half that
-- shrinks while the other grows and then takes its place. Pairs with the
-- functions of accept/termination-through-pairs.sw, which take a part.
type Tree = | Leaf | Node (kids: (Tree, Tree))

type Wrapped = | Wrap (tree: Tree)

def swap: (Nat, Nat) → Void
  | (a, b) => swap (b, a)

def swapHalves (p: (Nat, Nat)): Void := swapHalves (p.snd, p.fst)

def same (p: (Nat, Nat)): Void := same p

def sameAfterMatch (p: (Nat, Nat)): Void := match p with | (a, b) => sameAfterMatch p

def leafAgain: Tree → Void
  | Leaf   => leafAgain Leaf
  | Node k => leafAgain k.fst

def swapKids: Tree → Nat
  | Leaf   => 0
  | Node k => swapKids (Node (k.snd, k.fst))

def swapMatchedKids: Tree → Nat
  | Leaf        => 0
  | Node (l, r) => swapMatchedKids (Node (r, l))

def unwrap: Wrapped → Tree
  | Wrap t => t

def throughUnwrap: Tree → Nat
  | Leaf        => 0
  | Node (l, r) => throughUnwrap (unwrap (Wrap (Node (l, r))))

def rewrapped (w: Wrapped): Nat := match w with
  | Wrap Leaf          => 0
  | Wrap (Node (l, r)) => rewrapped (Wrap (Node (l, r)))

def feedsBack: (Nat, Nat) → Nat
  | (Succ a, b)    => feedsBack (a, Succ (Succ b))
  | (Zero, Succ b) => feedsBack (b, Zero)
  | (Zero, Zero)   => 0

def feedsBackMatched (a b: Nat): Nat := match (a, b) with
  | (Succ a, b)    => feedsBackMatched a (Succ (Succ b))
  | (Zero, Succ b) => feedsBackMatched b Zero
  | (Zero, Zero)   => 0

def firstRebuilt (p: (Tree, Nat)): Nat := match p.fst with
  | Leaf      => 0
  | Node kids => firstRebuilt (Node kids, p.snd)

def takesTurns: (Tree, Tree) → Nat
  | (Leaf, _)        => 0
  | (Node (l, r), t) => takesTurns (t, Node (l, r))
