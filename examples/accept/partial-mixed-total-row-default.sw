-- `Tree.size` has a parameter with a default, and its body needs its row
-- variable total (it hands a computation in `{e}` to a pure helper), so its
-- signature and its default are read again partway through its check. The
-- partial `Box.size` is joined to it only by what `tree.size` might mean, and
-- is checked apart (SW-8980).
import Std (Fail)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

type Tree = | Node (children: List Tree)
type Box = { tree: Tree }

def Tree.size (tree: Tree) (each: () → {Fail | e} Nat) (extra: Nat := 1): {e} Nat := match tree with
  | Node children => runJob (MkJob each) + extra + sizes children each

def sizes (trees: List Tree) (each: () → {Fail | e} Nat): {e} Nat := match trees with
  | [] => 0
  | [tree, ..rest] => tree.size each + sizes rest each

def Box.size (box: Box) (again: Bool := True): {Partial} Nat :=
  if again then Box.size box (again := False) else box.tree.size (() => 1)

test "two trees" := Box.size { tree = Node [Node []] } == 4
