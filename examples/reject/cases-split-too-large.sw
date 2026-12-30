-- expect-error: E-CASES
-- `grow 20 (seed b)` is a small value, its two halves shared, but written out
-- it is a tree of over 2 million nodes, and `b` is in every leaf of it. So a
-- split of `b` would write the goal out in full, and `cases` gives up before
-- that (SW-2606). It then splits `b` in the goal as it is written
-- (accept/cases-split-beside-its-own-hash.sw), which proves nothing here, as
-- the two trees differ where `b` is `False`.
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

theorem pickGrown ∀ (b: Bool): pick b (grow 20 (seed b)) = grow 20 Leaf := cases
