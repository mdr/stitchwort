-- A recursion on the members of a list read by a field, `node.kids`, under
-- `decreasing Node.size node`: no pattern takes `node` apart, and a member is
-- still seen to be smaller.
import Std (Array, List, Nat, Option)

type Node = { value: Nat, kids: List Node }

def Node.total (node: Node): Nat
    decreasing Node.size node
:=
  node.value + (node.kids.attach.map (part => Node.total part.value)).sum

-- With something else in the measure, and other parameters.
def Node.more (node: Node) (extra: Nat): Nat
    decreasing Node.size node + extra
:=
  extra + (node.kids.attach.map (part => Node.more part.value extra)).sum

-- In an array, and in one of several fields.
type Row (a: Type) = { here: a, cells: Array (Row a), rest: List (Row a) }

def Row.count (row: Row a): Nat
    decreasing Row.size row
:=
  1
    + (row.cells.toList.attach.map (part => Row.count part.value)).sum
    + (row.rest.attach.map (part => Row.count part.value)).sum

-- Of a value that a pattern has reached.
type Chain = { next: Option Chain, kids: List Chain }

def Chain.count (chain: Chain): Nat
    decreasing Chain.size chain
:=
  match chain with
    | { next = Some rest, .. } => 1 + (rest.kids.attach.map (part => Chain.count part.value)).sum
    | { kids, .. } => (kids.attach.map (part => Chain.count part.value)).sum

theorem Node.totalExample: Node.total { value = 1, kids = [{ value = 2, kids = [] }] } = 3 := byComputing
