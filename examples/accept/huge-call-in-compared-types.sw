-- Two copies of a type holding a call that computes to a huge value
-- (`grow 44 (Leaf x)` has 2^44 nodes) are compared as calls, not unfolded:
-- the statement `make x = make x` checks the type of each side against
-- `Eq`'s type argument. Unfolding them ran until the step limit, about
-- 15 s of the fuzzer's smaller limit in test builds (SW-6578).
import Std (Eq, Nat)

type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)

def grow: Nat → Tree → Tree
  | Zero, tree => tree
  | Succ n, tree => grow n (Node tree tree)

type Wrap (t: Tree) = | MkWrap (n: Nat)

def make (x: Nat): Wrap (grow 44 (Leaf x)) := MkWrap x

theorem same ∀ (x: Nat): make x = make x := byComputing
