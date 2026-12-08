-- Two record types in one file, each with its transported instances. An
-- instance's interface in a library file not yet loaded when the module's
-- declarations are collected (`VectorSpace` here) must still order the
-- instance after its superclasses' instances (`Point.instNeg`), or a second
-- type's instances can push those later and the first type's
-- `VectorSpace` fails to find them (SW-6303). `Segment` is also a vector
-- space built from `Point`'s.

import Std (Add, Eq, Iso, Neg, Rat, Sub, VectorSpace)

type Point = { x: Rat, y: Rat }

def Point.iso: Iso Point (Rat, Rat) :=
  { to = p => (p.x, p.y), from = q => { x = q.fst, y = q.snd }, fromTo = p => byComputing, toFrom = q => byComputing }

instance Point.instAdd: Add Point := Add.transport Point.iso
instance Point.instSub: Sub Point := Sub.transport Point.iso
instance Point.instNeg: Neg Point := Neg.transport Point.iso
instance Point.instVectorSpace: VectorSpace Point Rat := VectorSpace.transport Point.iso

def Point.of (x y: Rat): Point := { x = x, y = y }

type Other = { a: Rat, b: Rat }

def Other.iso: Iso Other (Rat, Rat) :=
  { to = o => (o.a, o.b), from = q => { a = q.fst, b = q.snd }, fromTo = o => byComputing, toFrom = q => byComputing }

instance Other.instAdd: Add Other := Add.transport Other.iso

type Segment = { start: Point, end: Point }

def Segment.iso: Iso Segment (Point, Point) := {
  to = s => (s.start, s.end),
  from = q => { start = q.fst, end = q.snd },
  fromTo = s => byComputing,
  toFrom = q => byComputing
}

instance Segment.instAdd: Add Segment := Add.transport Segment.iso
instance Segment.instSub: Sub Segment := Sub.transport Segment.iso
instance Segment.instNeg: Neg Segment := Neg.transport Segment.iso
instance Segment.instVectorSpace: VectorSpace Segment Rat := VectorSpace.transport Segment.iso

test "scaling a point still works beside the other types" := VectorSpace.scale 2 (Point.of 1 3) == Point.of 2 6

test "an Other adds as its pair" :=
  let o: Other := { a = 1, b = 2 }
  Other.iso.to (o + o) == (2, 4)

test "a segment adds, negates and scales point by point" :=
  let s: Segment := { start = Point.of 1 2, end = Point.of 3 4 }
  (s + s).end == Point.of 6 8 ∧ (-s).start == Point.of (-1) (-2) ∧ (VectorSpace.scale 3 s).start == Point.of 3 6
