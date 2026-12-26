-- expect-error: E-TERMINATION
-- A function given to `Option.map` calls the one being defined on what an
-- option in the value holds: as a `.name`, in full, with another argument, or
-- where the value also has a list. Each message has the program that checks
-- (examples/accept/recursion-through-option-field.sw).
import Std (List, Nat, Option)

type Node = { value: Nat, next: Option Node }

def Node.total (node: Node): Nat := node.value + (node.next.map (.total)).getOr 0

def Node.full (node: Node): Nat := node.value + (node.next.map (rest => Node.full rest)).getOr 0

def Node.weighted (node: Node) (depth: Nat): Nat :=
  node.value * depth + (node.next.map (rest => Node.weighted rest (depth + 1))).getOr 0

type Chain = | End | Link (value: Nat) (next: Option Chain)

def total: Chain → Nat
  | End => 0
  | Link value next => value + (next.map total).getOr 0

type Tree = { value: Nat, others: List Tree, first: Option Tree }

def Tree.leftmost (tree: Tree): Nat := (tree.first.map (.leftmost)).getOr tree.value

def Tree.sum (tree: Tree): Nat := tree.value + (tree.others.map (.sum)).sum
