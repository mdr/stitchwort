--| `Field`: a commutative ring where every number but 0 has a reciprocal,
--| so a nonzero factor cancels, as elimination over a field needs. The
--| facts every field shares (`inv x * x = 1`, a product is 0 only when a
--| factor is, `inv (inv x) = x`, …) are proved once from the interface's
--| laws. `Rat` has an instance here.
-- The laws the `Rat` instance is built from (`Rat.invZero`, `Rat.invOfNonzero`
-- and `Rat.mulInv`) are in std/Rat/Rat.sw, with the type, so that this file
-- needn't load Rat's field lemmas, which are in std/Rat/Field.sw.

--| Numbers you can add, subtract, multiply and divide by anything but 0 (a
--| field): the operations of the parent `CommutativeRing`, equality decided
--| through the parent `DecEq` (so code can ask `if nonzero: c ≠ Add.zero`),
--| and the reciprocal `inv`. `inv` is total: `inv 0` is 0, as dividing by 0
--| gives 0 for `Nat`, `Int` and `Rat`, and lemmas that need a number that
--| isn't 0 take it as a hypothesis. `zeroNeOne` rules out the one-element
--| ring, where 0 would be its own reciprocal.
interface Field (k: Type) = {
  ring: CommutativeRing k,
  decEq: DecEq k,
  inv: k → k,
  invZero: inv Add.zero = Add.zero,
  mulInv: ∀ (x: k) => x ≠ Add.zero → Mul.mul x (inv x) = Mul.one,
  zeroNeOne: (Add.zero: k) ≠ Mul.one
}

--| 0 isn't 1 in `Rat`.
theorem Rat.zeroNeOne: Rat.zero ≠ Rat.one := same =>
  let wrong: Rat.zero.num = Rat.one.num := Eq.cong Rat.num same
  Void.impossible (arithmetic [wrong])

--| `Rat` is a field, with `Rat.inv` as its reciprocal.
instance Rat.instField: Field Rat := {
  ring = Rat.instCommutativeRing,
  decEq = Rat.instDecEq,
  inv = Rat.inv,
  invZero = Rat.invZero,
  mulInv = Rat.mulInv,
  zeroNeOne = Rat.zeroNeOne
}

--| The reciprocal times the number is 1.
theorem Field.invMul ∀ [auto field: Field k] (x: k) (nonzero: x ≠ Add.zero): Field.inv x * x = Mul.one :=
  Eq.trans (CommutativeRing.mulComm (Field.inv x) x) (Field.mulInv x nonzero)

--| The reciprocal of a number that isn't 0 isn't 0.
theorem Field.invNonzero ∀ [auto field: Field k] (x: k) (nonzero: x ≠ Add.zero): Field.inv x ≠ Add.zero := zero =>
  Field.zeroNeOne
    (calc Add.zero
      _ = x * Add.zero := (CommutativeRing.mulZero x).flipped
      _ = x * Field.inv x := Eq.cong (t => x * t) zero.flipped
      _ = Mul.one := Field.mulInv x nonzero)

--| A product is 0 only when a factor is.
theorem Field.mulEqZero ∀ [auto field: Field k] (x y: k) (h: x * y = Add.zero): x = Add.zero ∨ y = Add.zero :=
  if zero: x = Add.zero then Inl zero
  else
    Inr
      (calc y
        _ = Mul.one * y := (Mul.oneMul y).flipped
        _ = Field.inv x * x * y := Eq.cong (t => t * y) (Field.invMul x zero).flipped
        _ = Field.inv x * (x * y) := Mul.assoc (Field.inv x) x y
        _ = Field.inv x * Add.zero := Eq.cong (t => Field.inv x * t) h
        _ = Add.zero := CommutativeRing.mulZero (Field.inv x))

--| Taking the reciprocal twice gives back the number.
theorem Field.invInv ∀ [auto field: Field k] (x: k): Field.inv (Field.inv x) = x :=
  if zero: x = Add.zero then rewrite zero then Eq.trans (Eq.cong Field.inv Field.invZero) Field.invZero
  else
    let y := Field.inv x
    calc Field.inv y
      _ = Mul.one * Field.inv y := (Mul.oneMul (Field.inv y)).flipped
      _ = x * y * Field.inv y := Eq.cong (t => t * Field.inv y) (Field.mulInv x zero).flipped
      _ = x * (y * Field.inv y) := Mul.assoc x y (Field.inv y)
      _ = x * Mul.one := Eq.cong (t => x * t) (Field.mulInv y (Field.invNonzero x zero))
      _ = x := Mul.mulOne x

--| Multiplying by a number that isn't 0 cancels: the pivot step of
--| elimination, `a * p = b * p → a = b`.
theorem Field.mulRightCancel ∀ [auto field: Field k] (a b p: k) (nonzero: p ≠ Add.zero) (h: a * p = b * p): a = b :=
  calc a
    _ = a * (p * Field.inv p) := (Eq.trans (Eq.cong (t => a * t) (Field.mulInv p nonzero)) (Mul.mulOne a)).flipped
    _ = a * p * Field.inv p := (Mul.assoc a p (Field.inv p)).flipped
    _ = b * p * Field.inv p := Eq.cong (t => t * Field.inv p) h
    _ = b * (p * Field.inv p) := Mul.assoc b p (Field.inv p)
    _ = b := Eq.trans (Eq.cong (t => b * t) (Field.mulInv p nonzero)) (Mul.mulOne b)

test "Rat's field: reciprocals" :=
  Field.inv (Rat.fraction 2 3) == Rat.fraction 3 2
    ∧ Field.inv (Rat.fraction (-1) 4) == -4
    ∧ Field.inv Rat.zero == Rat.zero
