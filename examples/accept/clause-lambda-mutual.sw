-- A clause lambda fed a parameter by a pipe, in recursive definitions:
-- `tree |> matches | …` is `(y => match y with …) tree`, and the group goes
-- to the kernel with that redex reduced (`crates/elab/src/beta_members.rs`),
-- so `kids`, matched out of `y`, is seen as a part of `tree`, as it is for
-- `match tree with …`.
-- Rejected neighbour: soundness/clause-lambda-rebuilt.sw, whose arm passes
-- the value rebuilt, no smaller.
import Std (List, Nat, Bool, Option)

type Tree = | Leaf | Node (label: Nat) (kids: List Tree)

def treesOk: List Tree → Bool
  | [] => True
  | [tree, ..rest] => treeOk tree && treesOk rest

-- `matches |`, calling the other member on a part.
def treeOk (tree: Tree): Bool := tree |> matches | Node label kids => label > 0 && treesOk kids

-- `match some |`, calling the other member on a part.
def treeLabel (tree: Tree): Option Nat :=
  tree |> match some | Node label kids => if treesOk kids then label else treesLabel kids

def treesLabel: List Tree → Nat
  | [] => 0
  | [tree, ..rest] => (treeLabel tree).getOrElse (treesLabel rest)

-- `match |` in a definition calling only itself.
def sumLabels (trees: List Tree): Nat :=
  trees
    |> match
      | [] => 0
      | [Leaf, ..rest] => sumLabels rest
      | [Node label kids, ..rest] => label + sumLabels kids + sumLabels rest

test "clause lambdas in recursive definitions" :=
  treeOk (Node 1 [Node 2 []])
    && !treeOk (Node 0 [])
    && treeLabel (Node 3 []) == Some 3
    && sumLabels [Node 1 [Node 2 [Leaf]], Node 3 []] == 6
