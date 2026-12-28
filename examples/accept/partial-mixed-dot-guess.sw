-- `tree.size`, with `tree` bound by a list pattern, is linked, before types
-- are known, to every `size` here, so the partial `Box.size` and the total
-- `Tree.size` look like one cycle. Its bodies show that they aren't: each is
-- checked with the definitions it really calls (SW-3775).
type Tree = | Node (children: List Tree)
type Box = { tree: Tree }
type Crate = { boxes: List Box }

def Tree.size: Tree → Nat
  | Node children => 1 + sizes children

def sizes: List Tree → Nat
  | [] => 0
  | [tree, ..rest] => tree.size + sizes rest

def Box.size (box: Box): {Partial} Nat := box.tree.size + Box.size box

-- `Tree.size` is total, so a proof computes with it.
theorem leaf: Tree.size (Node []) = 1 := byComputing

-- Two partial definitions, one of which calls the other by a dot call.
def Crate.size (crate: Crate): {Partial} Nat := match crate.boxes with
  | [] => 0
  | [box, ..rest] => box.size + Crate.size { boxes = rest }

def Crate.isEmpty (crate: Crate): Bool := match crate.boxes with
  | [] => True
  | [box, .._] =>
    match box.tree with
      | Node children => children.isEmpty

test "an empty crate" := Crate.size { boxes = [] } == 0
