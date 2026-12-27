-- What the notes of examples/reject/recursion-through-list-field.sw say to
-- write: the size as the measure, and `attach` on the list a pattern names.
import Std (List, Nat, Text)

type Node = { text: Text, content: List Node }

def Node.plain (node: Node): Text
    decreasing Node.size node
:=
  match node with | { content, .. } => Text.concat [node.text, ..content.attach.map (part => Node.plain part.value)]

def Node.indented (node: Node) (depth: Nat): Text
    decreasing Node.size node
:=
  match node with | { content, .. } => Text.concat (content.attach.map (part => Node.indented part.value (depth + 1)))

type Tree = | Leaf (size: Nat) | Many (name: Text) (parts: List Tree)

def total (tree: Tree): Nat
    decreasing Tree.size tree
:=
  match tree with
    | Leaf size => size
    | Many _ parts => (parts.attach.map (part => total part.value)).sum

theorem totalExample: total (Many "a" [Leaf 1, Many "b" [Leaf 2]]) = 3 := byComputing
