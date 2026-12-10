-- Every record, and every type with one constructor, whose fields are all
-- data gets `T.iso`, its isomorphism with the tuple of its fields, with no
-- line written (D4016, docs/proposals/iso-transport.md §2): `to` reads the
-- fields into a tuple nested to the right, `from` builds the value back,
-- and both round trips are proved.

import Std (Add, Iso, Neg, Rat, Sub, VectorSpace)

-- Two fields: a pair.
type Place = { x: Rat, y: Rat }

instance Place.instAdd: Add Place := Add.transport Place.iso
instance Place.instSub: Sub Place := Sub.transport Place.iso
instance Place.instNeg: Neg Place := Neg.transport Place.iso
instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso

-- One field: the field's type itself.
type GuardId = new Nat

-- A type parameter is an implicit one of `Box.iso`.
type Box (a: Type) = { left: a, right: a, label: Text }

-- An implicit field is a component like any other.
type Sized (a: Type) = | MkSized [count: Nat] (items: List a)

-- A record of records is a tuple of records, one level deep.
type Segment = { start: Place, end: Place }

-- A type's own `iso` replaces the generated one.
type Celsius = { degrees: Rat }

def Celsius.iso: Iso Celsius Rat :=
  { to = .degrees, from = d => { degrees = d }, fromTo = c => byComputing, toFrom = d => byComputing }

-- A recursive record has one too.
type Rose = { label: Nat, children: List Rose }

def Place.of (x y: Rat): Place := { x = x, y = y }

theorem Place.toIs ∀ (p: Place): Place.iso.to p = (p.x, p.y) := byComputing

-- A rule about an operation carried over by the iso is found in a goal
-- that uses it.
theorem Place.scaleOneThenZero ∀ (here: Place): Add.zero + VectorSpace.scale (1: Rat) here = here :=
  rewrite VectorSpace.scaleOne here, Add.zeroAdd here

theorem Box.fromIs ∀ (l r: Nat): Box.iso.from (l, (r, "b")) = { left = l, right = r, label = "b" } := byComputing

test "a place goes to its pair and back" :=
  Place.iso.to (Place.of 1 2) == (1, 2) ∧ Place.iso.from (3, 4) == Place.of 3 4

test "places add and scale as their pairs do" :=
  Place.of 1 2 + Place.of 3 4 == Place.of 4 6 ∧ VectorSpace.scale 2 (Place.of 1 3) == Place.of 2 6

test "a new type's iso is its value" := GuardId.iso.to (GuardId 7) == 7 ∧ GuardId.iso.from 7 == GuardId 7

test "an implicit field is in the tuple" := Sized.iso.to (MkSized [count := 2] ["a", "b"]) == (2, ["a", "b"])

test "a segment is a pair of places" :=
  Segment.iso.to { start = Place.of 0 0, end = Place.of 1 1 } == (Place.of 0 0, Place.of 1 1)

test "the type's own iso is the one used" := Celsius.iso.to { degrees = 5 } == 5

test "a rose tree's iso" :=
  (Rose.iso.to { label = 1, children = [] }).fst == 1 ∧ Rose.iso.from (2, []) == { label = 2, children = [] }

test "Iso.then and Iso.flipped compose generated isos" :=
  let both := Iso.then Place.iso Place.iso.flipped
  both.to (Place.of 1 2) == Place.of 1 2
