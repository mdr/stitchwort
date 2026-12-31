-- `cases` puts what a hypothesis says a variable is in its place, as it does
-- with an equation that a split gives (`h: n = 1 ∨ n = 2`), where nothing else
-- closes the goal.
import Std (Bool, Nat)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def grow (n: Nat) (tree: Tree): Tree := match n with
  | 0 => tree
  | Succ m => grow m (Node tree tree)

def pick (b: Bool) (tree: Tree): Tree := match b with
  | True => tree
  | False => tree

theorem pickedAtOne ∀ (n: Nat) (h: n = 1): (pick (n == 1) (grow 3 Leaf), Nat.leq n 2) = (grow 3 Leaf, True) := cases

-- The tree is never written out.
theorem pickedLarge ∀ (n: Nat) (h: 1 = n): (pick (n == 1) (grow 20 Leaf), Nat.leq n 2) = (grow 20 Leaf, True) := cases

-- What it is said to be need not be a constructor.
theorem sameGrowth ∀ (n m: Nat) (tree: Tree) (h: n = m + m): (grow n tree, True) = (grow (m + m) tree, True) := cases

-- A hypothesis about the variable is read with it in place too.
theorem inHypotheses ∀ (n m: Nat) (f: Nat → Bool) (h: n = m + 1) (held: f n = True): f (m + 1) = True := cases
