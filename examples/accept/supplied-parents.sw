-- An instance supplies the parents its type has no instance of
-- (docs/proposals/iso-transport.md §3b, D4017): `Place`'s vector space
-- contains an `Add Place`, a `Sub Place` and a `Neg Place`, so the one
-- instance line gives `+`, `-` and negation too. A parent declared on its
-- own is that type's instance, and the child must agree with it (`Pair`'s
-- `Add` here); a parameterised instance supplies a parameterised parent.

import Std (Add, Rat, VectorSpace)

type Place = { x: Rat, y: Rat }

instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso

def Place.of (x y: Rat): Place := { x = x, y = y }

test "+, - and negation come with the vector space" :=
  let a := Place.of 1 3
  let b := Place.of 4 1
  a + b == Place.of 5 4 ∧ a - b == Place.of (-3) 2 ∧ -a == Place.of (-1) (-3)

test "zero is the origin" := (Add.zero: Place) == Place.of 0 0

-- A supplied instance is folded by name as a declared one is, so a law of
-- its interface rewrites with it.
theorem Place.zeroAddHere ∀ (here: Place): Add.zero + here = here := rewrite Add.zeroAdd here

type Step = { dx: Rat, dy: Rat }

instance Step.instAdd: Add Step := Add.transport Step.iso

instance Step.instVectorSpace: VectorSpace Step Rat := VectorSpace.transport Step.iso

test "a declared parent stays, and the rest are supplied" :=
  let s: Step := { dx = 1, dy = 2 }
  s - s == Add.zero ∧ -s + s == Add.zero

interface Base (a: Type) = { op: a → a }

interface Child (a: Type) = { base: Base a, name: a → Text }

type Box (a: Type) = | MkBox (inner: a)

instance Box.instChild [auto c: Child a]: Child (Box a) :=
  { base = { op = match | MkBox v => MkBox (Base.op v) }, name = match | MkBox v => "box of ${Child.name v}" }

type Tally = | MkTally (count: Nat)

instance Tally.instChild: Child Tally := { base = { op = match | MkTally n => MkTally (n + 1) }, name = t => "tally" }

test "a parameterised instance supplies a parameterised parent" :=
  Base.op (MkBox (MkBox (MkTally 1))) == MkBox (MkBox (MkTally 2))
