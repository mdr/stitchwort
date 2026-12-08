-- A record that is a pair renamed gets the pair's instances from an `Iso`
-- and the `transport` functions (docs/proposals/multi-parameter-interfaces.md
-- §6): `Point` is `(Rat, Rat)`, so `+`, `-`, negation and scaling are the
-- pair's, in one line each.

import Std (Add, Eq, Iso, Neg, Rat, Sub, VectorSpace)

type Point = { x: Rat, y: Rat }

-- Both round trips are `byComputing`: a record built from a pair's halves
-- is that pair, and the other way round.
def Point.iso: Iso Point (Rat, Rat) :=
  { to = p => (p.x, p.y), from = q => { x = q.fst, y = q.snd }, fromTo = p => byComputing, toFrom = q => byComputing }

instance Point.instAdd: Add Point := Add.transport Point.iso
instance Point.instSub: Sub Point := Sub.transport Point.iso
instance Point.instNeg: Neg Point := Neg.transport Point.iso
instance Point.instVectorSpace: VectorSpace Point Rat := VectorSpace.transport Point.iso

def Point.of (x y: Rat): Point := { x = x, y = y }

test "+ and - on points are the pair's" :=
  let a := Point.of 1 3
  let b := Point.of 4 1
  a + b == Point.of 5 4 ∧ a - b == Point.of (-3) 2 ∧ -a == Point.of (-1) (-3)

test "scaling a point agrees with scaling its pair" :=
  let a := Point.of 1 3
  VectorSpace.scale 2 a == Point.of 2 6 ∧ Point.iso.to (VectorSpace.scale 2 a) == VectorSpace.scale 2 (Point.iso.to a)

test "zero is the origin" := (Add.zero: Point) == Point.of 0 0

test "Iso.then and Iso.flipped go there and back" :=
  let both := Iso.then Point.iso Point.iso.flipped
  both.to (Point.of 1 2) == Point.of 1 2 ∧ Point.iso.flipped.to (1, 2) == Point.of 1 2
