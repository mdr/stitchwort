-- What the branches of an unnamed condition know.
def thenKnows (xs: List Nat) (i x: Nat): Nat := if i < xs.length && xs.getLt i == x then xs.getLt i else 0

-- A search that stops at the end or at `x`: the recursion's measure needs the bound.
def find (xs: List Nat) (x i: Nat): Nat
    decreasing xs.length - i
:=
  if i < xs.length && xs.getLt i != x then find xs x (i + 1) else i

-- A guard with a name.
def arm (xs: List Nat) (i: Nat): Nat := match i with
  | j if inRange: j < xs.length => xs.getLt j
  | _ => 0
