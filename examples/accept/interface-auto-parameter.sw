-- An interface with two type parameters, a superclass about the first and
-- an `auto` parameter (docs/proposals/multi-parameter-interfaces.md, R1 and
-- R2): std's `VectorSpace (d k: Type) [auto field: Field k]`, and one of
-- this file's own over a commutative ring.

import Std (CommutativeRing, Eq, Field, Rat, VectorSpace)

-- `neg` is a superclass about `d`, the parameter instances are found by;
-- the ring on `k` is an `auto` parameter, in scope in the laws.
interface Scaling (d k: Type) [auto ring: CommutativeRing k] = {
  neg: Neg d,
  scale: k → d → d,
  scaleOne: ∀ (x: d) => scale Mul.one x = x,
  scaleAdd: ∀ (p: k) (x y: d) => scale p (Add.add x y) = Add.add (scale p x) (scale p y)
}

-- The superclass `neg` is left out, and found.
instance instScaling: Scaling Int Int :=
  { scale = p x => p * x, scaleOne = x => Mul.oneMul x, scaleAdd = p x y => CommutativeRing.mulAdd p x y }

-- Generic code asks for the field and the space. `x + x` on vectors comes
-- from the space's superclass `neg`, and `Mul.one + Mul.one` on scalars from
-- the field.
def double [auto field: Field k] [auto space: VectorSpace d k] (x: d): d := VectorSpace.scale (Mul.one + Mul.one) x

theorem doubleIsAdd ∀ [auto field: Field k] [auto space: VectorSpace d k] (x: d): double x = x + x := calc double x
  _ = VectorSpace.scale Mul.one x + VectorSpace.scale Mul.one x := VectorSpace.addScale Mul.one Mul.one x
  _ = x + VectorSpace.scale Mul.one x := Eq.cong (t => t + VectorSpace.scale Mul.one x) (VectorSpace.scaleOne x)
  _ = x + x := Eq.cong (t => x + t) (VectorSpace.scaleOne x)

-- A dictionary taken apart with dot notation.
def scaleWith [auto field: Field k] (space: VectorSpace d k) (p: k) (x: d): d := space.scale p x

-- A named alternative, its field given by name, passed by name.
def ratSpace: VectorSpace Rat Rat [field := Rat.instField] := VectorSpace.ofField [field := Rat.instField]

def twice [auto ring: CommutativeRing k] [auto scaling: Scaling d k] (x: d): d := Scaling.scale (Mul.one + Mul.one) x

test "the scalars come from the instance for the vectors" := double (Rat.fraction 1 3) == Rat.fraction 2 3
test "dot notation on a dictionary" := scaleWith ratSpace (Rat.fraction 1 2) 4 == 2
test "passed by name" := VectorSpace.scale [vectorSpace := ratSpace] 3 (Rat.fraction 1 6) == Rat.fraction 1 2
test "an interface of this file's" := twice (21: Int) == 42
