--| `Rat` is a field: every number but 0 has a reciprocal ([`Rat.mulInv`]),
--| so a nonzero factor cancels ([`Rat.divMulCancel`], [`Rat.mulDivCancel`]),
--| as elimination over the rationals needs. Also: whole numbers add and
--| multiply as `Int`s do ([`Rat.ofIntAdd`], [`Rat.ofIntMul`]), and adding a
--| number or multiplying by a positive one keeps the order ([`Rat.compareAdd`],
--| [`Rat.compareMulPos`]).
-- A file of its own, apart from Rat.sw, so that programs using `Rat`'s
-- operations don't check these. The proofs chain the `Add` and `Mul` laws
-- rather than use `algebra` at `Rat`: a library file gets that only where it
-- loads std/Ring/Generic.sw.

--| Multiplying by 0 gives 0.
theorem Rat.mulZero ∀ (x: Rat): x * Rat.zero = Rat.zero :=
  Rat.fractionOf (x.num * 0) (x.den * 1) (Nat.mulPos x.den 1 x.denPos byComputing) Rat.zero algebra

--| 0 times a number is 0.
theorem Rat.zeroMul ∀ (x: Rat): Rat.zero * x = Rat.zero := Eq.trans (Rat.mulComm Rat.zero x) (Rat.mulZero x)

--| The reciprocal of 0 is 0.
theorem Rat.invZero: Rat.zero.inv = Rat.zero := byComputing

--| Dividing by 0 gives 0.
theorem Rat.divZero ∀ (x: Rat): x.div Rat.zero = Rat.zero :=
  Eq.trans (Eq.cong (t => Rat.mul x t) Rat.invZero) (Rat.mulZero x)

--| The reciprocal of a number that isn't 0, as the fraction it computes.
theorem Rat.invOfNonzero ∀ (x: Rat)
    (nonzero: x ≠ Rat.zero):
    x.inv
      = Rat.fraction
        (x.num.sign * x.den.toInt)
        x.num.natAbs
        [positive := Int.natAbsPos x.num (Rat.numNonzero x nonzero)] :=
  Decidable.elimEq _ _ _ _ (h => byComputing) (r => Void.impossible (r nonzero))

--| A number times its reciprocal is 1.
theorem Rat.mulInv ∀ (x: Rat) (nonzero: x ≠ Rat.zero): x * x.inv = Rat.one :=
  let sign := Int.natAbsSign x.num
  let positive := Int.natAbsPos x.num (Rat.numNonzero x nonzero)
  Eq.trans
    (Eq.cong (t => Rat.mul x t) (Rat.invOfNonzero x nonzero))
    (Eq.trans
      (Rat.mulFraction x (x.num.sign * x.den.toInt) x.num.natAbs positive)
      (Rat.fractionOf
        (x.num * (x.num.sign * x.den.toInt))
        (x.den * x.num.natAbs)
        (Nat.mulPos x.den x.num.natAbs x.denPos positive)
        Rat.one
        (algebra [x.den.toInt * sign])))

--| The reciprocal times the number is 1.
theorem Rat.invMul ∀ (x: Rat) (nonzero: x ≠ Rat.zero): x.inv * x = Rat.one :=
  Eq.trans (Rat.mulComm x.inv x) (Rat.mulInv x nonzero)

--| The reciprocal of a number that isn't 0 isn't 0.
theorem Rat.invNonzero ∀ (x: Rat) (nonzero: x ≠ Rat.zero): x.inv ≠ Rat.zero := zero =>
  let one := Rat.mulInv x nonzero
  let none: x * x.inv = Rat.zero := rewrite zero then Rat.mulZero x
  let wrong: Rat.one.num = Rat.zero.num := Eq.cong Rat.num (Eq.trans one.flipped none)
  Void.impossible (arithmetic [wrong])

--| Multiplying by the reciprocal and then by the number gives back what was
--| multiplied: `(a * x.inv) * x = a`.
theorem Rat.mulInvMul ∀ (a x: Rat) (nonzero: x ≠ Rat.zero): a * x.inv * x = a :=
  Eq.trans (Rat.mulAssoc a x.inv x) (Eq.trans (Eq.cong (t => Rat.mul a t) (Rat.invMul x nonzero)) (Rat.mulOne a))

--| Multiplying by the number and then by its reciprocal gives back what was
--| multiplied: `(a * x) * x.inv = a`.
theorem Rat.mulMulInv ∀ (a x: Rat) (nonzero: x ≠ Rat.zero): a * x * x.inv = a :=
  Eq.trans (Rat.mulAssoc a x x.inv) (Eq.trans (Eq.cong (t => Rat.mul a t) (Rat.mulInv x nonzero)) (Rat.mulOne a))

--| Taking the reciprocal twice gives back the number.
theorem Rat.invInv ∀ (x: Rat): x.inv.inv = x :=
  if nonzero: x = Rat.zero then rewrite nonzero then Eq.trans (Eq.cong Rat.inv Rat.invZero) Rat.invZero
  else
    let y := x.inv
    let z := y.inv
    calc z
      _ = Rat.one * z := (Rat.oneMul z).flipped
      _ = y * x * z := Eq.cong (t => Rat.mul t z) (Rat.invMul x nonzero).flipped
      _ = x * y * z := Eq.cong (t => Rat.mul t z) (Rat.mulComm y x)
      _ = x := Rat.mulMulInv x y (Rat.invNonzero x nonzero)

--| Dividing is multiplying by the reciprocal.
theorem Rat.divEq ∀ (x y: Rat): x.div y = x * y.inv := byComputing

--| Dividing by `p` and multiplying by it again gives back the number: the
--| pivot step of elimination.
theorem Rat.divMulCancel ∀ (a p: Rat) (nonzero: p ≠ Rat.zero): a.div p * p = a := Rat.mulInvMul a p nonzero

--| Multiplying by `p` and dividing by it again gives back the number.
theorem Rat.mulDivCancel ∀ (a p: Rat) (nonzero: p ≠ Rat.zero): (a * p).div p = a := Rat.mulMulInv a p nonzero

--| A product is 0 only when a factor is.
theorem Rat.mulEqZero ∀ (x y: Rat) (h: x * y = Rat.zero): x = Rat.zero ∨ y = Rat.zero :=
  if zero: x = Rat.zero then Inl zero
  else
    Inr
      (calc y
        _ = y * x * x.inv := (Rat.mulMulInv y x zero).flipped
        _ = x * y * x.inv := Eq.cong (t => Rat.mul t x.inv) (Rat.mulComm y x)
        _ = Rat.zero * x.inv := Eq.cong (t => Rat.mul t x.inv) h
        _ = Rat.zero := Rat.zeroMul x.inv)

-- Whole numbers

--| Whole numbers add as `Int`s do.
theorem Rat.ofIntAdd ∀ (m n: Int): Rat.ofInt (m + n) = Rat.ofInt m + Rat.ofInt n :=
  (Rat.fractionOf (m * 1 + n * 1) (1 * 1) byComputing (Rat.ofInt (m + n)) algebra).flipped

--| Whole numbers multiply as `Int`s do.
theorem Rat.ofIntMul ∀ (m n: Int): Rat.ofInt (m * n) = Rat.ofInt m * Rat.ofInt n :=
  (Rat.fractionOf (m * n) (1 * 1) byComputing (Rat.ofInt (m * n)) algebra).flipped

--| Whole numbers negate as `Int`s do.
theorem Rat.ofIntNeg ∀ (n: Int): Rat.ofInt (0 - n) = -Rat.ofInt n :=
  Rat.ext (Rat.ofInt (0 - n)) (-Rat.ofInt n) byComputing byComputing

--| Whole numbers subtract as `Int`s do.
theorem Rat.ofIntSub ∀ (m n: Int): Rat.ofInt (m - n) = Rat.ofInt m - Rat.ofInt n :=
  Eq.trans
    (Eq.cong Rat.ofInt (algebra: m - n = m + (0 - n)))
    (Eq.trans (Rat.ofIntAdd m (0 - n)) (Eq.cong (r => Rat.ofInt m + r) (Rat.ofIntNeg n)))

-- Order

--| Comparing two fractions compares their cross products.
theorem Rat.compareFraction ∀ (n n': Int) (d d': Nat)
    (positive: 0 < d)
    (positive': 0 < d'):
    Rat.compare (Rat.fraction n d [positive := positive]) (Rat.fraction n' d' [positive := positive'])
      = Int.compare (n * d'.toInt) (n' * d.toInt) :=
  let m := Rat.fraction n d [positive := positive]
  let m' := Rat.fraction n' d' [positive := positive']
  let self := Rat.fractionCrossSelf n d positive
  let self' := Rat.fractionCrossSelf n' d' positive'
  Int.compareScaled
    (m.num * m'.den.toInt)
    (m'.num * m.den.toInt)
    (n * d'.toInt)
    (n' * d.toInt)
    (d.toInt * d'.toInt)
    (m.den.toInt * m'.den.toInt)
    (arithmetic [Nat.mulPos d d' positive positive'])
    (arithmetic [Nat.mulPos m.den m'.den m.denPos m'.denPos])
    (algebra [m'.den.toInt * d'.toInt * self, m.den.toInt * d.toInt * self'])

--| Adding the same number to both sides keeps their order.
theorem Rat.compareAdd ∀ (x y z: Rat): Rat.compare (x + z) (y + z) = Rat.compare x y :=
  Eq.trans
    (Rat.compareFraction
      (x.num * z.den.toInt + z.num * x.den.toInt)
      (y.num * z.den.toInt + z.num * y.den.toInt)
      (x.den * z.den)
      (y.den * z.den)
      (Nat.mulPos x.den z.den x.denPos z.denPos)
      (Nat.mulPos y.den z.den y.denPos z.denPos))
    (Int.compareScaled
      ((x.num * z.den.toInt + z.num * x.den.toInt) * (y.den * z.den).toInt)
      ((y.num * z.den.toInt + z.num * y.den.toInt) * (x.den * z.den).toInt)
      (x.num * y.den.toInt)
      (y.num * x.den.toInt)
      1
      (z.den.toInt * z.den.toInt)
      byComputing
      (arithmetic [Nat.mulPos z.den z.den z.denPos z.denPos])
      algebra)

--| Multiplying both sides by a positive number keeps their order.
theorem Rat.compareMulPos ∀ (x y z: Rat) (positive: Rat.zero < z): Rat.compare (x * z) (y * z) = Rat.compare x y :=
  let raw := Int.lessOfCompare (0 * z.den.toInt) (z.num * 1) positive
  let above: 0 < z.num := arithmetic [raw]
  let product := Int.mulNonneg (z.num - 1) z.den.toInt arithmetic arithmetic
  let expand: (z.num - 1) * z.den.toInt = z.num * z.den.toInt - z.den.toInt := algebra
  let scale: 0 < z.num * z.den.toInt := arithmetic [product, expand, z.denPos]
  Eq.trans
    (Rat.compareFraction
      (x.num * z.num)
      (y.num * z.num)
      (x.den * z.den)
      (y.den * z.den)
      (Nat.mulPos x.den z.den x.denPos z.denPos)
      (Nat.mulPos y.den z.den y.denPos z.denPos))
    (Int.compareScaled
      (x.num * z.num * (y.den * z.den).toInt)
      (y.num * z.num * (x.den * z.den).toInt)
      (x.num * y.den.toInt)
      (y.num * x.den.toInt)
      1
      (z.num * z.den.toInt)
      byComputing
      scale
      algebra)

test "rat: mulInv" := Rat.fraction (-3) 7 * (Rat.fraction (-3) 7).inv == Rat.one
test "rat: divMulCancel" := (Rat.fraction 5 2).div (Rat.fraction 3 4) * Rat.fraction 3 4 == Rat.fraction 5 2
test "rat: invInv" := (Rat.fraction (-3) 7).inv.inv == Rat.fraction (-3) 7 ∧ Rat.zero.inv.inv == Rat.zero
