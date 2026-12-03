import Std (Nat, List)
type Tree = | Leaf | Node (kids: (Tree, Tree))
type W = | MkW (t: Tree)

def f1: (Nat, Nat) → Void
  | (a, b) => f1 (b, a)
def f2 (p: (Nat, Nat)): Void := f2 (p.snd, p.fst)
def f3 (p: (Nat, Nat)): Void := f3 p
def f4 (p: (Nat, Nat)): Void := match p with | (a, b) => f4 p
def g1: Tree → Void
  | Leaf => g1 Leaf
  | Node k => g1 k.fst
def g2: Tree → Nat
  | Leaf => 0
  | Node k => g2 (Node (k.snd, k.fst))
def g3: Tree → Nat
  | Leaf => 0
  | Node (l, r) => g3 (Node (r, l))
def unwrap: W → Tree
  | MkW t => t
def g4: Tree → Nat
  | Leaf => 0
  | Node (l, r) => g4 (unwrap (MkW (Node (l, r))))
def g5 (w: W): Nat := match w with
  | MkW Leaf => 0
  | MkW (Node (l, r)) => g5 (MkW (Node (l, r)))
def k: (Nat, Nat) → Nat
  | (Succ a, b) => k (a, Succ (Succ b))
  | (Zero, Succ b) => k (b, Zero)
  | (Zero, Zero) => 0
def k2 (a b: Nat): Nat := match (a, b) with
  | (Succ a2, b2) => k2 a2 (Succ (Succ b2))
  | (Zero, Succ b2) => k2 b2 Zero
  | (Zero, Zero) => 0
def g6 (p: (Tree, Nat)): Nat := match p.fst with
  | Leaf => 0
  | Node kids => g6 (Node kids, p.snd)
def g7: (Tree, Tree) → Nat
  | (Leaf, _) => 0
  | (Node (l, r), t) => g7 (t, Node (l, r))
