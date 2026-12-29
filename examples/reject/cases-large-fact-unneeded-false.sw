-- expect-error: E-CASES
-- `cases` going on without a large fact proves nothing false: `pick` can give
-- `n` itself.
import Std (Nat)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def full: Nat → Tree
  | 0 => Leaf
  | Succ n => (let half := full n; Node half half)

def pick (tree: Tree) (n: Nat): Nat := match tree with
  | Leaf => 0
  | Node _ _ => n

theorem pickBelow ∀ (tree: Tree) (n: Nat) (other: tree ≠ full 22): pick tree n < n + 0 := cases
