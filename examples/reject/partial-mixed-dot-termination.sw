-- expect-error: E-TERMINATION
-- `Tree.size` calls itself through a dot call and never ends. That a partial
-- `size` is checked apart from it doesn't make it total (SW-3775).
type Tree = | Node (children: List Tree)
type Box = { tree: Tree }

def Tree.size (tree: Tree): Nat := match [tree] with
  | [] => 0
  | [same, .._] => same.size + 1

def Box.size (box: Box): {Partial} Nat := match [box.tree] with
  | [] => 0
  | [tree, .._] => tree.size + Box.size box
