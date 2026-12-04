-- `arithmetic` reads every fact in scope, and a term in one whose value is
-- huge written out (`grow 30 (Leaf x)` has 2^30 nodes, though it computes
-- in 30 steps) is an atom written as the call, not a resource error: the
-- goal doesn't need the fact, or needs it only as an unknown (SW-5986).

import Std (Eq)

type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)

def grow: Nat → Tree → Tree
  | Zero, tree => tree
  | Succ n, tree => grow n (Node tree tree)

def depthAt: Nat → Tree → Nat
  | Zero, _ => 0
  | Succ k, Leaf _ => k
  | Succ k, Node l _ => depthAt k l

theorem alongForTheRide ∀ (x k a b: Nat) (wide: 2 * a - 1 ≤ b) (big: depthAt k (grow 30 (Leaf x)) = b): a ≤ b :=
  arithmetic [wide]

theorem aLetAlongForTheRide ∀ (x k a b: Nat) (wide: 2 * a - 1 ≤ b) (big: depthAt k (grow 30 (Leaf x)) = b): a ≤ b :=
  let sized: depthAt k (grow 30 (Leaf x)) + 1 = b + 1 := Eq.cong (n => n + 1) big
  let longEnough: a ≤ b := arithmetic [wide]
  longEnough

theorem usedAsAnAtom ∀ (x k b: Nat) (big: depthAt k (grow 30 (Leaf x)) < b): depthAt k (grow 30 (Leaf x)) + 1 ≤ b :=
  arithmetic

theorem usedAsAnIntAtom ∀ (x k: Nat) (b: Int) (big: (depthAt k (grow 30 (Leaf x))).toInt < b): 0 < b := arithmetic
