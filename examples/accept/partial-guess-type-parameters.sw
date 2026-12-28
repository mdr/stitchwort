-- `next.steps`, with `next` bound by a list pattern, may mean either `steps`
-- until types are known, so the two partial definitions look like one group,
-- whose members would need the same type parameters. They only call
-- themselves, or one the other (SW-8980).
type Tree = | Leaf
type Box = { tree: Tree }

def Tree.steps [a: Type] (tree: Tree) (x: a): {Partial} a := match [tree] with
  | [] => x
  | [next, .._] => next.steps x

def Box.steps (box: Box): {Partial} Nat := match [box.tree] with
  | [] => 0
  | [tree, .._] => tree.steps 3 + Box.steps box

-- Nor need they have the same abilities.
def Tree.show (tree: Tree): {Partial} Text := match [tree] with
  | [] => "none"
  | [next, .._] => next.show

def Box.show (box: Box): {Partial, IO} () := match [box.tree] with
  | [] => ()
  | [tree, .._] =>
    IO.print tree.show
    Box.show box

-- A partial function in a function it returns: `Tree.size` is no member of
-- `Box.size`'s group, so it may be used there as any other function.
def Tree.size (tree: Tree): {Partial} Nat := match [tree] with
  | [] => 0
  | [next, .._] => next.size

def Box.size (box: Box) (again: Bool): {Partial} (() → {Partial} Nat) := match [box.tree] with
  | [] => (() => 0)
  | [tree, .._] => if again then Box.size box False else (() => tree.size)
