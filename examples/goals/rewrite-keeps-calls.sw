-- The goal after a `rewrite` keeps the calls the source wrote, where it
-- doesn't rewrite inside them: `grow 2 (Leaf x)` computes at once to a
-- tree, but stays the call, as it was before the `rewrite` (SW-5989).
import Std (Nat)

type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)

def grow: Nat → Tree → Tree
  | Zero, tree => tree
  | Succ n, tree => grow n (Node tree tree)

def depthAt: Nat → Tree → Nat
  | Zero, _ => 0
  | Succ k, Leaf _ => k
  | Succ k, Node l _ => depthAt k l

theorem onTheGoal ∀ (x k b: Nat) (same: b = k): depthAt k (grow 2 (Leaf x)) = b := rewrite same then ?
