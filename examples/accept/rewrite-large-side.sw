-- expect-warning: W-REWRITE-UNCONFIRMED
-- A `rewrite` by a fact whose side is huge written out (`grow 30 (Leaf x)`
-- has 2^30 nodes, though it computes in 30 steps) rewrites where the side
-- is shown, as written, and doesn't run out (SW-5989). The goal is too
-- large for the usual search over what it computes to, hence the warning.

type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)

def grow: Nat → Tree → Tree
  | Zero, tree => tree
  | Succ n, tree => grow n (Node tree tree)

def depthAt: Nat → Tree → Nat
  | Zero, _ => 0
  | Succ k, Leaf _ => k
  | Succ k, Node l _ => depthAt k l

theorem onTheGoal ∀ (x k b: Nat) (big: depthAt k (grow 30 (Leaf x)) = b): depthAt k (grow 30 (Leaf x)) + 0 = b :=
  rewrite big

theorem atAFact ∀ (x k b: Nat)
    (same: b = k)
    (big: depthAt k (grow 30 (Leaf x)) = b):
    depthAt k (grow 30 (Leaf x)) = k :=
  rewrite same at big then big
