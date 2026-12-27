-- expect-error: E-DECREASING
-- A member of another node's list isn't smaller than this node
-- (examples/accept/recursion-without-a-pattern.sw).
import Std (List, Nat)

type Node = { value: Nat, kids: List Node }

def Node.others (node: Node) (other: Node): Nat
    decreasing Node.size node
:=
  (other.kids.attach.map (part => Node.others part.value other)).sum
