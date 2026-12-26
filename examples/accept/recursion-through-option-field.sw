-- What the notes of examples/reject/recursion-through-option-field.sw say to
-- write: a pattern names the option, and a `match` on it names what it holds,
-- a part of the value, so no measure is needed.
import Std (List, Nat, Option)

type Node = { value: Nat, next: Option Node }

def Node.total (node: Node): Nat := match node with
  | { value, next } =>
    value
      + (match next with
        | Some rest => Node.total rest
        | None => 0)

def Node.weighted (node: Node) (depth: Nat): Nat := match node with
  | { value, next } =>
    value * depth
      + (match next with
        | Some rest => Node.weighted rest (depth + 1)
        | None => 0)

type Chain = | End | Link (value: Nat) (next: Option Chain)

def total (chain: Chain): Nat := match chain with
  | End => 0
  | Link value next =>
    value
      + (match next with
        | Some rest => total rest
        | None => 0)

theorem totalExample: total (Link 1 (Some (Link 2 None))) = 3 := byComputing

-- With a list beside the option, whose elements need the size.
type Tree = { value: Nat, first: Option Tree, others: List Tree }

def Tree.count (tree: Tree): Nat
    decreasing Tree.size tree
:=
  match tree with
    | { first, others, .. } =>
      1
        + (match first with
          | Some rest => Tree.count rest
          | None => 0)
        + (others.attach.map (part => Tree.count part.value)).sum
