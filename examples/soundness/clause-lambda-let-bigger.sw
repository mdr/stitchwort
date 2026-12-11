-- expect-error: E-TERMINATION
-- A clause lambda fed a `let`-bound value bigger than the parameter, in a
-- group: the lambda is reduced before the kernel sees it
-- (`crates/elab/src/beta_members.rs`), so `kids` is a part of `big`, which
-- is `Node 0 [tree]`, not of `tree`: `kids` is `[tree]`, no smaller.
-- (`treeOk Leaf` would loop.)
-- Neighbour: accept/clause-lambda-mutual.sw, which pipes the parameter.
type Tree = | Leaf | Node (label: Nat) (kids: List Tree)

def treesOk: List Tree → Bool
  | [] => True
  | [tree, ..rest] => treeOk tree && treesOk rest

def treeOk (tree: Tree): Bool :=
  let big := Node 0 [tree]
  big |> matches | Node _ kids => treesOk kids
