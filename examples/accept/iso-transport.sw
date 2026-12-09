-- A record that is a pair renamed gets the pair's instances from its
-- generated `Iso` and the `transport` functions
-- (docs/proposals/multi-parameter-interfaces.md §6): `Point` is `(Rat,
-- Rat)`, as `Point.iso` says (D4016), so the vector space is the pair's, in
-- one line, and it supplies `+`, `-` and negation, which it contains
-- (D4017). `Bearing` is the pair the other way round, by an `Iso` written
-- by hand.

import Std (Add, Iso, Rat, VectorSpace)

type Point = { x: Rat, y: Rat }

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

-- East first, as `(x, y)` is, though the record lists north first.
type Bearing = { north: Rat, east: Rat }

def Bearing.iso: Iso Bearing (Rat, Rat) := {
  to = b => (b.east, b.north),
  from = p => { north = p.snd, east = p.fst },
  fromTo = b => byComputing,
  toFrom = p => byComputing
}

instance Bearing.instVectorSpace: VectorSpace Bearing Rat := VectorSpace.transport Bearing.iso

test "a bearing adds as its pair, east first" :=
  let b: Bearing := { north = 1, east = 2 }
  Bearing.iso.to (b + b) == (4, 2) ∧ (b - b) == Add.zero
