-- A total definition that returns a partial function, which it names by a dot
-- call: `box.tree` may be any type with a `steps` until types are known, so
-- the two look like a cycle. The partial one is finished first (SW-3775).
type Tree = | Leaf | Node (first: Tree)
type Box = { tree: Tree }

def Box.steps (box: Box): Nat → {Partial} Nat := box.tree.steps

def Tree.steps (tree: Tree) (n: Nat): {Partial} Nat := match tree with
  | Leaf => n
  | Node first =>
    match [first] with
      | [] => n
      | [next, .._] => next.steps (n + 1)

test "two steps" := Box.steps { tree = Node (Node Leaf) } 0 == 2
