-- expect-error: E-TERMINATION
-- A clause lambda fed a parameter by a pipe, in a group, reduced before the
-- kernel sees it (`crates/elab/src/beta_members.rs`): the reduction only puts
-- `tree` where the lambda's variable was, so a call on the value rebuilt
-- from its own pattern is still no smaller, and going round
-- `treeOk → treesOk → treeOk` nothing gets smaller. (`treeOk (Node 1 [])`
-- would loop.)
-- Neighbour: accept/clause-lambda-mutual.sw, whose arm passes `kids`.
type Tree = | Leaf | Node (label: Nat) (kids: List Tree)

def treesOk: List Tree → Bool
  | [] => True
  | [tree, ..rest] => treeOk tree && treesOk rest

def treeOk (tree: Tree): Bool := tree |> matches
  | Node label kids => treesOk [Node label kids]
