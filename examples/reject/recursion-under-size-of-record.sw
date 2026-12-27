-- expect-error: E-DECREASING
-- Both sizes compute to a successor, and the goal to one about what is under
-- it: the error is still about the measure (SW-8733).
import Std (List, Nat)

type Node = { value: Nat, kids: List Node }

def total (nodes others: List Node): Nat
    decreasing Node.size { value = 0, kids = nodes }
:=
  match nodes with
    | [] => 0
    | [node, ..rest] => node.value + total others rest
