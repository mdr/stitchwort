-- An abstract type's home, proving with its functions' generated equations.
namespace Tr
import Std (Nat)

--| A binary tree's shape. Abstract: outside `Tr` it is measured with `size`.
abstract type Tree = | Leaf | Node (left: Tree) (right: Tree)

--| How many leaves.
def Tree.size: Tree -> Nat
  | Leaf => 1
  | Node l r => l.size + r.size

theorem Tree.sizeNode ∀ (l r: Tree): (Node l r).size = l.size + r.size := Tree.size.eq2 l r

theorem Tree.sizeLeaf: Tree.size Leaf = 1 := rewrite Tree.size.unfold

theorem Tree.sizePositive ∀ (t: Tree): t.size ≥ 1 :=
  Tree.size.induct (t n => n ≥ 1) byComputing (l r hl hr => arithmetic) t
