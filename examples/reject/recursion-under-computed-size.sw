-- expect-error: E-DECREASING
-- That a member of a list is smaller than the list says nothing of a list that
-- isn't inside the value
-- (examples/accept/recursion-under-computed-size.sw).
import Std (List, Nat, Option)

type Node = { value: Nat, next: Option Node, kids: List Node }

def Node.others (node: Node) (others: List Node): Nat
    decreasing Node.size node
:=
  match node with
    | { next = None, .. } => (others.attach.map (part => Node.others part.value others)).sum
    | _ => 0
