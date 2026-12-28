-- `Box.size`'s type mentions `Tree.size`, and `tree.size`, with `tree` bound
-- by a list pattern, may mean `Box.size` until types are known. It doesn't,
-- so `Tree.size` is finished first (SW-8980).
type Tree = | Node (children: List Tree)
type Box = { tree: Tree }
type Sized (n: Nat) = { label: Text }

def Box.size (box: Box): Sized (Tree.size box.tree) := { label = "box" }

def Tree.size: Tree → Nat
  | Node children => 1 + sizes children

def sizes: List Tree → Nat
  | [] => 0
  | [tree, ..rest] => tree.size + sizes rest

theorem Box.sizeLabel ∀ (box: Box): box.size.label = "box" := byComputing

-- A part that needs one that waits, by a dot call: `base` is finished after
-- `Can.top` and before `Tin.top`.
type Tin = { box: Box }
type Can = { tin: Tin }

def Tin.top (tin: Tin): Sized (base []) := { label = "tin" }

def base: List Can → Nat
  | [] => 0
  | [can, ..rest] => can.top + base rest

def Can.top (can: Can): Nat := can.tin.box.tree.size

test "no cans" := base [] == 0
