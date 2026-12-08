--| `VectorSpace`: vectors you can add and scale by the numbers of a field,
--| with the facts every vector space shares (scaling by 0 or scaling 0 gives
--| 0, scaling by -1 negates) proved once from the interface's laws. A field
--| is a space over itself (`VectorSpace.ofField`); `Rat` has an instance
--| here.
-- (docs/proposals/multi-parameter-interfaces.md, stage 1; D4008-D4010)

--| Vectors `d` you can add, negate and scale by the numbers `k` of a field
--| (a vector space over `k`). The vector type comes first and decides its
--| scalars: the instance for `d` says what `k` is, so `VectorSpace.scale 2
--| place` knows `2` is a `Rat`. The field is the `auto` parameter `field`,
--| not a parent, so two spaces over one `k` share it; generic code asks for
--| both, `[auto field: Field k] [auto space: VectorSpace d k]`. `+`, `-` and
--| prefix `-` on vectors come from the parent `neg`. The laws are the four
--| that tie scaling to the field's `*` and `+` and the vectors' `+`.
interface VectorSpace (d k: Type) [auto field: Field k] = {
  neg: Neg d,
  scale: k → d → d,
  scaleOne: ∀ (x: d) => scale Mul.one x = x,
  scaleMul: ∀ (p q: k) (x: d) => scale (Mul.mul p q) x = scale p (scale q x),
  scaleAdd: ∀ (p: k) (x y: d) => scale p (Add.add x y) = Add.add (scale p x) (scale p y),
  addScale: ∀ (p q: k) (x: d) => scale (Add.add p q) x = Add.add (scale p x) (scale q x)
}

--| A field as a vector space over itself: scaling is multiplying. Not an
--| instance for every type at once (an instance is for a type name); each
--| field type gets a one-line instance from it, as `Rat.instVectorSpace`
--| does, and generic code over `[auto field: Field k]` passes it by name.
def VectorSpace.ofField [auto field: Field k]: VectorSpace k k := {
  neg = field.ring.neg,
  scale = p x => p * x,
  scaleOne = x => Mul.oneMul x,
  scaleMul = p q x => Mul.assoc p q x,
  scaleAdd = p x y => CommutativeRing.mulAdd p x y,
  addScale = p q x => CommutativeRing.addMul p q x
}

--| `Rat` is a vector space over itself.
instance Rat.instVectorSpace: VectorSpace Rat Rat := VectorSpace.ofField

--| Scaling by 0 gives the zero vector.
theorem VectorSpace.scaleZeroLeft ∀ [auto field: Field k] [auto space: VectorSpace d k] (x: d):
    VectorSpace.scale (Add.zero: k) x = Add.zero :=
  let y := VectorSpace.scale (Add.zero: k) x
  let double: y + y = y := calc y + y
    _ = VectorSpace.scale ((Add.zero: k) + Add.zero) x := (VectorSpace.addScale Add.zero Add.zero x).flipped
    _ = y := Eq.cong (p => VectorSpace.scale p x) (Add.zeroAdd (Add.zero: k))
  calc y
    _ = y + y + -y := (Neg.addNegCancel y y).flipped
    _ = y + -y := Eq.cong (t => t + -y) double
    _ = Add.zero := Neg.addNeg y

--| Scaling the zero vector gives the zero vector.
theorem VectorSpace.scaleZeroRight ∀ [auto field: Field k] [auto space: VectorSpace d k] (p: k):
    VectorSpace.scale p (Add.zero: d) = Add.zero :=
  let y := VectorSpace.scale p (Add.zero: d)
  let double: y + y = y := calc y + y
    _ = VectorSpace.scale p ((Add.zero: d) + Add.zero) := (VectorSpace.scaleAdd p Add.zero Add.zero).flipped
    _ = y := Eq.cong (x => VectorSpace.scale p x) (Add.zeroAdd (Add.zero: d))
  calc y
    _ = y + y + -y := (Neg.addNegCancel y y).flipped
    _ = y + -y := Eq.cong (t => t + -y) double
    _ = Add.zero := Neg.addNeg y

--| Scaling by -1 negates.
theorem VectorSpace.negScale ∀ [auto field: Field k] [auto space: VectorSpace d k] (x: d):
    VectorSpace.scale (-(Mul.one: k)) x = -x :=
  Neg.negOfAddEqZero x
    (VectorSpace.scale (-(Mul.one: k)) x)
    (calc x + VectorSpace.scale (-(Mul.one: k)) x
      _ = VectorSpace.scale Mul.one x + VectorSpace.scale (-(Mul.one: k)) x :=
        Eq.cong (t => t + VectorSpace.scale (-(Mul.one: k)) x) (VectorSpace.scaleOne x).flipped
      _ = VectorSpace.scale (Mul.one + -(Mul.one: k)) x := (VectorSpace.addScale Mul.one (-(Mul.one: k)) x).flipped
      _ = VectorSpace.scale (Add.zero: k) x := Eq.cong (p => VectorSpace.scale p x) (Neg.addNeg (Mul.one: k))
      _ = Add.zero := VectorSpace.scaleZeroLeft x)

test "Rat as a space over itself: scaling multiplies" :=
  VectorSpace.scale (Rat.fraction 1 2) (Rat.fraction 2 3) == Rat.fraction 1 3
    ∧ VectorSpace.scale (-(Mul.one: Rat)) (Rat.fraction 2 3) == -Rat.fraction 2 3

--| A pair of spaces over one field is a space over it: add, negate and scale
--| componentwise. The second half must be over the same `k` the first half's
--| instance found. Here, not beside `Pair.instAdd` (`core/AddMul.sw`),
--| because the interface is declared in this file.
instance Pair.instVectorSpace [auto field: Field k] [auto first: VectorSpace d1 k] [auto second: VectorSpace d2 k]:
    VectorSpace (d1, d2) k :=
  {
    neg = Pair.instNeg,
    scale = c p => (VectorSpace.scale c p.fst, VectorSpace.scale c p.snd),
    scaleOne = p => Eq.cong2 MkPair (VectorSpace.scaleOne p.fst) (VectorSpace.scaleOne p.snd),
    scaleMul = c e p => Eq.cong2 MkPair (VectorSpace.scaleMul c e p.fst) (VectorSpace.scaleMul c e p.snd),
    scaleAdd = c p q => Eq.cong2 MkPair (VectorSpace.scaleAdd c p.fst q.fst) (VectorSpace.scaleAdd c p.snd q.snd),
    addScale = c e p => Eq.cong2 MkPair (VectorSpace.addScale c e p.fst) (VectorSpace.addScale c e p.snd)
  }

test "pairs of Rats add, subtract and negate componentwise" :=
  let x: (Rat, Rat) := (1, 3)
  let y: (Rat, Rat) := (4, 1)
  x + y == (5, 4) ∧ x - y == (-3, 2) ∧ -x == (-1, -3)

test "scaling a pair of Rats scales both halves" :=
  let x: (Rat, Rat) := (1, 3)
  VectorSpace.scale 2 x == (2, 6)

test "nested pairs add, negate and scale through both levels" :=
  let x: ((Rat, Rat), Rat) := ((1, 2), 3)
  x + x == ((2, 4), 6) ∧ -x == ((-1, -2), -3) ∧ VectorSpace.scale 2 x == ((2, 4), 6)

--| A vector space on `d` from one on `e` along an isomorphism (`Iso`,
--| `Iso/Iso.sw`), over the same scalars: scaling is the other side's, done
--| there (`scale c x = from (scale c (to x))`), and `+`, `-` and negation
--| come from `Neg.transport`. Here, not in `Iso/Iso.sw`, because the
--| interface is declared in this file.
def VectorSpace.transport (iso: Iso d e) [auto field: Field k] [auto space: VectorSpace e k]: VectorSpace d k := {
  neg = Neg.transport iso,
  scale = c x => iso.from (VectorSpace.scale c (iso.to x)),
  scaleOne = x =>
    calc iso.from (VectorSpace.scale Mul.one (iso.to x))
      _ = iso.from (iso.to x) := Eq.cong (t => iso.from t) (VectorSpace.scaleOne (iso.to x))
      _ = x := iso.fromTo x,
  scaleMul = c e2 x =>
    calc iso.from (VectorSpace.scale (Mul.mul c e2) (iso.to x))
      _ = iso.from (VectorSpace.scale c (VectorSpace.scale e2 (iso.to x))) :=
        Eq.cong (t => iso.from t) (VectorSpace.scaleMul c e2 (iso.to x))
      _ = iso.from (VectorSpace.scale c (iso.to (iso.from (VectorSpace.scale e2 (iso.to x))))) :=
        Eq.cong (t => iso.from (VectorSpace.scale c t)) (iso.toFrom (VectorSpace.scale e2 (iso.to x))).flipped,
  scaleAdd = c x y =>
    calc iso.from (VectorSpace.scale c (iso.to (iso.from (Add.add (iso.to x) (iso.to y)))))
      _ = iso.from (VectorSpace.scale c (Add.add (iso.to x) (iso.to y))) :=
        Eq.cong (t => iso.from (VectorSpace.scale c t)) (iso.toFrom (Add.add (iso.to x) (iso.to y)))
      _ = iso.from (Add.add (VectorSpace.scale c (iso.to x)) (VectorSpace.scale c (iso.to y))) :=
        Eq.cong (t => iso.from t) (VectorSpace.scaleAdd c (iso.to x) (iso.to y))
      _ = iso.from
          (Add.add
            (iso.to (iso.from (VectorSpace.scale c (iso.to x))))
            (iso.to (iso.from (VectorSpace.scale c (iso.to y))))) :=
        Eq.cong2
          (s t => iso.from (Add.add s t))
          (iso.toFrom (VectorSpace.scale c (iso.to x))).flipped
          (iso.toFrom (VectorSpace.scale c (iso.to y))).flipped,
  addScale = c e2 x =>
    calc iso.from (VectorSpace.scale (Add.add c e2) (iso.to x))
      _ = iso.from (Add.add (VectorSpace.scale c (iso.to x)) (VectorSpace.scale e2 (iso.to x))) :=
        Eq.cong (t => iso.from t) (VectorSpace.addScale c e2 (iso.to x))
      _ = iso.from
          (Add.add
            (iso.to (iso.from (VectorSpace.scale c (iso.to x))))
            (iso.to (iso.from (VectorSpace.scale e2 (iso.to x))))) :=
        Eq.cong2
          (s t => iso.from (Add.add s t))
          (iso.toFrom (VectorSpace.scale c (iso.to x))).flipped
          (iso.toFrom (VectorSpace.scale e2 (iso.to x))).flipped
}
