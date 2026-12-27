-- A recursion on the members of a list under `decreasing T.size x`, where the
-- patterns have taken more of `x` apart than the list: `next = None`, a list's
-- first elements, or a value inside the value. The size has then computed
-- further, and a member is still seen to be smaller.
import Std (Array, List, Nat, Option)

type Node = { value: Nat, next: Option Node, kids: List Node }

def Node.total (node: Node): Nat
    decreasing Node.size node
:=
  match node with
    | { value, next = None, kids } => value + (kids.attach.map (part => Node.total part.value)).sum
    | { value, next = Some rest, kids } =>
      value + Node.total rest + (kids.attach.map (part => Node.total part.value)).sum

def Node.some (node: Node): Nat
    decreasing Node.size node
:=
  match node with
    | { kids = [], .. } => 0
    | { next = Some { kids, .. }, .. } => (kids.attach.map (part => Node.some part.value)).sum
    | { next = None, kids = [_, _, ..rest], .. } => (rest.attach.map (part => Node.some part.value)).sum
    | { next = None, kids = [{ kids, .. }], .. } => (kids.attach.map (part => Node.some part.value)).sum

-- With something else in the measure.
def Node.more (node: Node) (extra: Nat): Nat
    decreasing Node.size node + extra
:=
  match node with
    | { kids, next = None, .. } => (kids.attach.map (part => Node.more part.value extra)).sum
    | { kids, .. } => (kids.attach.map (part => Node.more part.value 0)).sum

type Two = { left: List Two, right: List Two }

def Two.count (two: Two): Nat
    decreasing Two.size two
:=
  match two with
    | { left = [], right } => 1 + (right.attach.map (part => Two.count part.value)).sum
    | { left = [_, ..left], right } =>
      1 + (right.attach.map (part => Two.count part.value)).sum + (left.attach.map (part => Two.count part.value)).sum

type Row (a: Type) = { cells: Array (Row a), rest: List (Row a), here: a }

def Row.count (row: Row a): Nat
    decreasing Row.size row
:=
  match row with
    | { cells, rest, .. } =>
      1
        + (cells.toList.attach.map (part => Row.count part.value)).sum
        + (rest.attach.map (part => Row.count part.value)).sum

theorem Two.countExample: Two.count { left = [], right = [{ left = [], right = [] }] } = 2 := byComputing
