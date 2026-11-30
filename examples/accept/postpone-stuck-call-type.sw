-- A waiting check whose type is later solved to a call stuck on an unknown
-- waits on that unknown, as it waited on the type's own. Here `keep`'s
-- result type is `List.map`'s `{e} b`, which can't compute while the effect
-- row `e` is unknown: the record literal and the `.moved` call inside wait
-- until it is fixed, as they do with the lambda written in place.

import Std (List)

type Pt = { x: Nat, y: Nat }

def Pt.moved (p: Pt): Pt := { x = p.x + 1, y = p.y }

def both [a: Type] (first second: a): a := first

-- A record literal.
def kept: List Pt :=
  let keep := p => both p { x = 1, y = 2 }
  [{ x = 3, y = 4 }] |> List.map keep

def keptPrefix: List Pt :=
  let keep := p => both p { x = 1, y = 2 }
  List.map [{ x = 3, y = 4 }] keep

test "a record literal" :=
  let keep := p => both p { x = 1, y = 2 }
  (List.map [{ x = 3, y = 4 }] keep).length == 1

-- A dot call.
def moved: List Pt :=
  let move := p => both p (both p p).moved
  [{ x = 3, y = 4 }] |> List.map move

test "a dot call" :=
  let move := p => both p (both p p).moved
  (List.map [{ x = 3, y = 4 }] move).length == 1
