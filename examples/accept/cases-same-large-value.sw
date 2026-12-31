-- Two sides that are the same value but for a call to open, `pick True tree`
-- against `tree`, are told to be equal without comparing what the tree computes
-- to, over two million nodes written out. Compared whole in each of the cases
-- that the `∨` makes, they took more steps than a `cases` has.
import Std (Bool, Nat)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def grow (n: Nat) (tree: Tree): Tree := match n with
  | 0 => tree
  | Succ m => grow m (Node tree tree)

def pick (b: Bool) (tree: Tree): Tree := match b with
  | True => tree
  | False => tree

theorem pickedEitherWay ∀ (n: Nat)
    (h: n = 1 ∨ n = 2):
    (pick (n == 1) (grow 20 Leaf), Nat.leq n 2) = (grow 20 Leaf, True) :=
  cases
