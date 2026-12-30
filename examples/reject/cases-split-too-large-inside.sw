-- expect-error: E-CASES-BUDGET
-- A split of `b` would write out the tree, of over a million nodes, and there
-- is no making it in the goal as it is written either (as in
-- cases-split-too-large.sw): `leftOf b` tests what the tree computes to, and `b`
-- is tested only inside that. So `cases` says that the case is too large to
-- split, though the theorem is true.
import Std (Bool)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def grow (n: Nat) (tree: Tree): Tree := match n with
  | 0 => tree
  | Succ m => grow m (Node tree tree)

def seed (b: Bool): Tree := match b with
  | True => Leaf
  | False => Node Leaf Leaf

def pick (b: Bool) (tree: Tree): Tree := match b with
  | True => tree
  | False => tree

def leftOf (b: Bool): Tree := match grow 20 (seed b) with
  | Leaf => Leaf
  | Node left _ => pick b left

theorem leftIsHalf ∀ (b: Bool): leftOf b = grow 19 (seed b) := cases
