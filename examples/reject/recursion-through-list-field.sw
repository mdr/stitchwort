-- expect-error: E-TERMINATION
-- A function given to `map` calls the one being defined on the elements of a
-- list in the value: as a `.name`, in full, with another argument, or with a
-- measure still to be given. Each message has the program that checks
-- (examples/accept/recursion-through-list-field.sw).
import Std (List, Nat, Text)

type Node = { text: Text, content: List Node }

def Node.plain (node: Node): Text := Text.concat [node.text, ..node.content.map (.plain)]

def Node.full (node: Node): Text := Text.concat [node.text, ..node.content.map (part => Node.full part)]

def Node.indented (node: Node) (depth: Nat): Text :=
  Text.concat (node.content.map (part => Node.indented part (depth + 1)))

type Tree = | Leaf (size: Nat) | Many (name: Text) (parts: List Tree)

def total: Tree → Nat
  | Leaf size => size
  | Many _ parts => (parts.map total).sum

def attached (tree: Tree): Nat := match tree with
  | Leaf size => size
  | Many _ parts => (parts.attach.map (part => attached part.value)).sum
