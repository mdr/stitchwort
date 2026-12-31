-- expect-error: E-TYPE-MISMATCH
-- Only `bad` is wrong. The theorems wait for it, though their goals compute to
-- more than ten thousand nodes: those got errors of their own (SW-8114).
import Std (Bool, List, Nat)

def bad: Nat := "text"

def uses (n: Nat): Nat := n + bad

def long: Nat → List Nat
  | 0 => []
  | Succ k => [k, ..long k]

theorem computed ∀ (xs: List Nat): [uses 1, ..long 6000] = xs := byComputing

theorem given ∀ (xs: List Nat) (same: [uses 1, ..long 6000] = xs): [uses 2, ..long 6000] = xs := same

type Tree = | Leaf (value: Nat) | Node (left: Tree) (right: Tree)

def full: Nat → Tree
  | 0 => Leaf 1
  | Succ k =>
    let half := full k
    Node half half

--| A tree of 2^40 leaves, which is forty values that share theirs.
theorem shared ∀ (tree: Tree): Node (full 40) (Leaf (uses 1)) = tree := byComputing
