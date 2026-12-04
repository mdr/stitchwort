-- A hypothesis prints with the calls the source wrote, like the goal, and
-- what it computes to on the line under it (D3954): `grow 2 (Leaf x)`
-- computes at once to a tree, but stays the call (SW-5994).
import Std (Nat)

type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)

def grow: Nat → Tree → Tree
  | Zero, tree => tree
  | Succ n, tree => grow n (Node tree tree)

def depthAt: Nat → Tree → Nat
  | Zero, _ => 0
  | Succ k, Leaf _ => k
  | Succ k, Node l _ => depthAt k l

theorem fromAFact ∀ (x k: Nat) (deep: depthAt k (grow 2 (Leaf x)) = k): k = k := ?

-- Computed, `grow 6 (Leaf x)` is a tree of 64 leaves: too long to help, so
-- there is no `computes to` line under the fact.
theorem fromABigFact ∀ (x k: Nat) (deep: depthAt k (grow 6 (Leaf x)) = k): k = k := ?

-- After `rewrite … at`, the fact still keeps the call.
theorem afterRewrite ∀ (x k b: Nat) (same: k = b) (deep: depthAt k (grow 2 (Leaf x)) = k): b = b :=
  rewrite same at deep then ?
