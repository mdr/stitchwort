-- A fact that computes quickly to something enormous, a tree of eight million
-- nodes that shares its parts, and that the goal has nothing to do with,
-- doesn't keep `cases` from the proof, though no case could be written out
-- with it.
import Std (Nat)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def full: Nat → Tree
  | 0 => Leaf
  | Succ n => (let half := full n; Node half half)

def pick (tree: Tree) (n: Nat): Nat := match tree with
  | Leaf => 0
  | Node _ _ => n

theorem pickAtMost ∀ (tree: Tree) (n: Nat) (other: tree ≠ full 22): pick tree n ≤ n := cases
