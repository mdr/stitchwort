--| `CommutativeRing`: numbers you can add, subtract and multiply, in any
--| order, with the facts every such type shares (`x * 0 = 0`,
--| `-(x + y) = -x + -y`, `ofNat` respecting `+` and `*`, …), proved once
--| from the interface's laws. `algebra` works at every type with an
--| instance (std/Ring/Generic.sw); `Int` has one here and `Mod n` in
--| std/Mod/Mod.sw.
-- (docs/proposals/ring-algebra.md §3; D3953)

--| Numbers you can add, subtract and multiply, in any order (a commutative
--| ring): `+`, `-` and prefix `-` through the parent `Neg` (and its parents
--| `Sub` and `Add`), `*` through the parent `Mul`, and the two laws those
--| lack, that multiplying commutes and distributes over adding. `ofNat` is
--| how the type writes a whole number and `pow` its own power function,
--| each pinned down by its laws, so that `algebra` reads `Mod.ofNat 3` and
--| `Mod.pow x 3` as the numbers and powers they are.
interface CommutativeRing (a: Type) = {
  neg: Neg a,
  mul: Mul a,
  mulComm: ∀ (x y: a) => Mul.mul x y = Mul.mul y x,
  mulAdd: ∀ (x y z: a) => Mul.mul x (Add.add y z) = Add.add (Mul.mul x y) (Mul.mul x z),
  ofNat: Nat → a,
  ofNatZero: ofNat 0 = Add.zero,
  ofNatSucc: ∀ (k: Nat) => ofNat (Succ k) = Add.add (ofNat k) Mul.one,
  pow: a → Nat → a,
  powZero: ∀ (x: a) => pow x 0 = Mul.one,
  powSucc: ∀ (x: a) (k: Nat) => pow x (Succ k) = Mul.mul x (pow x k)
}

--| `x` to the power `exponent`, by repeated multiplication: `Int.pow x 0`
--| is 1.
def Int.pow (x: Int): (exponent: Nat) → Int
  | Zero => OfNat 1
  | Succ k => x * Int.pow x k

instance Int.instCommutativeRing: CommutativeRing Int := {
  neg = Int.instNeg,
  mul = Int.instMul,
  mulComm = Int.mulComm,
  mulAdd = Int.mulDistribLeft,
  ofNat = OfNat,
  ofNatZero = byComputing,
  ofNatSucc = k => byComputing,
  pow = Int.pow,
  powZero = x => byComputing,
  powSucc = x k => byComputing
}

-- Adding

--| Adding zero on the right changes nothing.
theorem CommutativeRing.addZero ∀ [auto ring: CommutativeRing a] (x: a): x + Add.zero = x :=
  Eq.trans (Add.comm x Add.zero) (Add.zeroAdd x)

--| The first two of three summands swap.
theorem CommutativeRing.addLeftComm ∀ [auto ring: CommutativeRing a] (x y z: a): x + (y + z) = y + (x + z) := calc x
  + (y + z)
  _ = x + y + z := (Add.assoc x y z).flipped
  _ = y + x + z := Eq.cong (t => t + z) (Add.comm x y)
  _ = y + (x + z) := Add.assoc y x z

--| Adding `y` and then `-y` gives back `x`.
theorem CommutativeRing.addNegCancel ∀ [auto ring: CommutativeRing a] (x y: a): x + y + -y = x := calc x + y + -y
  _ = x + (y + -y) := Add.assoc x y (-y)
  _ = x + Add.zero := Eq.cong (t => x + t) (Neg.addNeg y)
  _ = x := CommutativeRing.addZero x

--| The same summand on the right of both sides cancels.
theorem CommutativeRing.addRightCancel ∀ [auto ring: CommutativeRing a] (x y z: a) (h: x + z = y + z): x = y := calc x
  _ = x + z + -z := (CommutativeRing.addNegCancel x z).flipped
  _ = y + z + -z := Eq.cong (t => t + -z) h
  _ = y := CommutativeRing.addNegCancel y z

--| A number that adds to `x` to make zero is `-x`.
theorem CommutativeRing.negOfAddEqZero ∀ [auto ring: CommutativeRing a] (x y: a) (h: x + y = Add.zero): y = -x := calc y
  _ = Add.zero + y := (Add.zeroAdd y).flipped
  _ = x + -x + y := Eq.cong (t => t + y) (Neg.addNeg x).flipped
  _ = x + y + -x :=
    Eq.trans (Add.assoc x (-x) y) (Eq.trans (Eq.cong (t => x + t) (Add.comm (-x) y)) (Add.assoc x y (-x)).flipped)
  _ = Add.zero + -x := Eq.cong (t => t + -x) h
  _ = -x := Add.zeroAdd (-x)

--| Negating twice gives back the number.
theorem CommutativeRing.negNeg ∀ [auto ring: CommutativeRing a] (x: a): -(-x) = x :=
  (CommutativeRing.negOfAddEqZero (-x) x (Eq.trans (Add.comm (-x) x) (Neg.addNeg x))).flipped

--| Zero negated is zero.
theorem CommutativeRing.negZero ∀ [auto ring: CommutativeRing a]: -(Add.zero: a) = Add.zero :=
  (CommutativeRing.negOfAddEqZero Add.zero Add.zero (Add.zeroAdd Add.zero)).flipped

--| Negating a sum negates each summand.
theorem CommutativeRing.negAdd ∀ [auto ring: CommutativeRing a] (x y: a): -(x + y) = -x + -y :=
  (CommutativeRing.negOfAddEqZero
    (x + y)
    (-x + -y)
    (calc x + y + (-x + -y)
      _ = x + (y + (-x + -y)) := Add.assoc x y (-x + -y)
      _ = x + (-x + (y + -y)) := Eq.cong (t => x + t) (CommutativeRing.addLeftComm y (-x) (-y))
      _ = x + (-x + Add.zero) := Eq.cong (t => x + (-x + t)) (Neg.addNeg y)
      _ = x + -x := Eq.cong (t => x + t) (CommutativeRing.addZero (-x))
      _ = Add.zero := Neg.addNeg x)).flipped

--| Subtracting is adding the negative.
theorem CommutativeRing.subEq ∀ [auto ring: CommutativeRing a] (x y: a): x - y = x + -y := calc x - y
  _ = x + -y + y - y :=
    Eq.cong
      (t => t - y)
      (calc x
        _ = x + Add.zero := (CommutativeRing.addZero x).flipped
        _ = x + (-y + y) := Eq.cong (t => x + t) (Eq.trans (Add.comm (-y) y) (Neg.addNeg y)).flipped
        _ = x + -y + y := (Add.assoc x (-y) y).flipped)
  _ = x + -y := Sub.addSub (x + -y) y

-- Multiplying

--| Multiplying distributes over adding, from the right.
theorem CommutativeRing.addMul ∀ [auto ring: CommutativeRing a] (x y z: a): (x + y) * z = x * z + y * z := calc (x + y)
  * z
  _ = z * (x + y) := CommutativeRing.mulComm (x + y) z
  _ = z * x + z * y := CommutativeRing.mulAdd z x y
  _ = x * z + y * z := Eq.cong2 (t u => t + u) (CommutativeRing.mulComm z x) (CommutativeRing.mulComm z y)

--| Anything times zero is zero.
theorem CommutativeRing.mulZero ∀ [auto ring: CommutativeRing a] (x: a): x * Add.zero = Add.zero :=
  (CommutativeRing.addRightCancel Add.zero
    (x * Add.zero)
    (x * Add.zero)
    (calc Add.zero + x * Add.zero
      _ = x * Add.zero := Add.zeroAdd (x * Add.zero)
      _ = x * (Add.zero + Add.zero) := Eq.cong (t => x * t) (Add.zeroAdd Add.zero).flipped
      _ = x * Add.zero + x * Add.zero := CommutativeRing.mulAdd x Add.zero Add.zero)).flipped

--| Zero times anything is zero.
theorem CommutativeRing.zeroMul ∀ [auto ring: CommutativeRing a] (x: a): Add.zero * x = Add.zero :=
  Eq.trans (CommutativeRing.mulComm Add.zero x) (CommutativeRing.mulZero x)

--| Times a negative is the negative of the product.
theorem CommutativeRing.mulNeg ∀ [auto ring: CommutativeRing a] (x y: a): x * -y = -(x * y) :=
  CommutativeRing.negOfAddEqZero
    (x * y)
    (x * -y)
    (calc x * y + x * -y
      _ = x * (y + -y) := (CommutativeRing.mulAdd x y (-y)).flipped
      _ = x * Add.zero := Eq.cong (t => x * t) (Neg.addNeg y)
      _ = Add.zero := CommutativeRing.mulZero x)

--| A negative times anything is the negative of the product.
theorem CommutativeRing.negMul ∀ [auto ring: CommutativeRing a] (x y: a): -x * y = -(x * y) := calc -x * y
  _ = y * -x := CommutativeRing.mulComm (-x) y
  _ = -(y * x) := CommutativeRing.mulNeg y x
  _ = -(x * y) := Eq.cong (Neg.neg: a → a) (CommutativeRing.mulComm y x)

--| The first two of three factors swap.
theorem CommutativeRing.mulLeftComm ∀ [auto ring: CommutativeRing a] (x y z: a): x * (y * z) = y * (x * z) := calc x
  * (y * z)
  _ = x * y * z := (Mul.assoc x y z).flipped
  _ = y * x * z := Eq.cong (t => t * z) (CommutativeRing.mulComm x y)
  _ = y * (x * z) := Mul.assoc y x z

--| The middle two of four factors swap.
theorem CommutativeRing.mulMulSwap ∀ [auto ring: CommutativeRing a] (w x y z: a): w * x * (y * z) = w * y * (x * z) :=
  calc w * x * (y * z)
    _ = w * (x * (y * z)) := Mul.assoc w x (y * z)
    _ = w * (y * (x * z)) := Eq.cong (t => w * t) (CommutativeRing.mulLeftComm x y z)
    _ = w * y * (x * z) := (Mul.assoc w y (x * z)).flipped

-- Whole numbers

--| One, written as a whole number, is one.
theorem CommutativeRing.ofNatOne ∀ [auto ring: CommutativeRing a]: (CommutativeRing.ofNat 1: a) = Mul.one :=
  calc (CommutativeRing.ofNat 1: a)
    _ = CommutativeRing.ofNat 0 + Mul.one := CommutativeRing.ofNatSucc 0
    _ = Add.zero + Mul.one := Eq.cong (t => t + Mul.one) CommutativeRing.ofNatZero
    _ = Mul.one := Add.zeroAdd Mul.one

--| `ofNat` respects adding. By induction on `n`, one `ofNatSucc` a step.
theorem CommutativeRing.ofNatAdd ∀ [auto ring: CommutativeRing a] (m n: Nat):
    (CommutativeRing.ofNat (m + n): a) = CommutativeRing.ofNat m + CommutativeRing.ofNat n :=
  match n with
    | Zero =>
      calc (CommutativeRing.ofNat (m + 0): a)
        _ = CommutativeRing.ofNat m := Eq.cong CommutativeRing.ofNat (Nat.addZero m)
        _ = CommutativeRing.ofNat m + Add.zero := (CommutativeRing.addZero (CommutativeRing.ofNat m)).flipped
        _ = CommutativeRing.ofNat m + CommutativeRing.ofNat 0 :=
          Eq.cong (t => CommutativeRing.ofNat m + t) CommutativeRing.ofNatZero.flipped
    | Succ n =>
      calc (CommutativeRing.ofNat (m + Succ n): a)
        _ = CommutativeRing.ofNat (Succ (m + n)) := Eq.cong CommutativeRing.ofNat (Nat.addSucc m n)
        _ = CommutativeRing.ofNat (m + n) + Mul.one := CommutativeRing.ofNatSucc (m + n)
        _ = CommutativeRing.ofNat m + CommutativeRing.ofNat n + Mul.one :=
          Eq.cong (t => t + Mul.one) (CommutativeRing.ofNatAdd m n)
        _ = CommutativeRing.ofNat m + (CommutativeRing.ofNat n + Mul.one) :=
          Add.assoc (CommutativeRing.ofNat m) (CommutativeRing.ofNat n) Mul.one
        _ = CommutativeRing.ofNat m + CommutativeRing.ofNat (Succ n) :=
          Eq.cong (t => CommutativeRing.ofNat m + t) (CommutativeRing.ofNatSucc n).flipped

--| `ofNat` respects multiplying. By induction on `n`: `m * (n + 1)` is
--| `m + m * n`, which `ofNatAdd` and `mulAdd` split the same way.
theorem CommutativeRing.ofNatMul ∀ [auto ring: CommutativeRing a] (m n: Nat):
    (CommutativeRing.ofNat (m * n): a) = CommutativeRing.ofNat m * CommutativeRing.ofNat n :=
  match n with
    | Zero =>
      calc (CommutativeRing.ofNat (m * 0): a)
        _ = CommutativeRing.ofNat 0 := Eq.cong CommutativeRing.ofNat (Nat.mulZero m)
        _ = Add.zero := CommutativeRing.ofNatZero
        _ = CommutativeRing.ofNat m * Add.zero := (CommutativeRing.mulZero (CommutativeRing.ofNat m)).flipped
        _ = CommutativeRing.ofNat m * CommutativeRing.ofNat 0 :=
          Eq.cong (t => CommutativeRing.ofNat m * t) CommutativeRing.ofNatZero.flipped
    | Succ n =>
      calc (CommutativeRing.ofNat (m * Succ n): a)
        _ = CommutativeRing.ofNat (m + m * n) := Eq.cong CommutativeRing.ofNat (Nat.mulSucc m n)
        _ = CommutativeRing.ofNat m + CommutativeRing.ofNat (m * n) := CommutativeRing.ofNatAdd m (m * n)
        _ = CommutativeRing.ofNat (m * n) + CommutativeRing.ofNat m :=
          Add.comm (CommutativeRing.ofNat m) (CommutativeRing.ofNat (m * n))
        _ = CommutativeRing.ofNat m * CommutativeRing.ofNat n + CommutativeRing.ofNat m * Mul.one :=
          Eq.cong2 (t u => t + u) (CommutativeRing.ofNatMul m n) (Mul.mulOne (CommutativeRing.ofNat m)).flipped
        _ = CommutativeRing.ofNat m * (CommutativeRing.ofNat n + Mul.one) :=
          (CommutativeRing.mulAdd (CommutativeRing.ofNat m) (CommutativeRing.ofNat n) Mul.one).flipped
        _ = CommutativeRing.ofNat m * CommutativeRing.ofNat (Succ n) :=
          Eq.cong (t => CommutativeRing.ofNat m * t) (CommutativeRing.ofNatSucc n).flipped

test "Int's instance: whole numbers and powers" :=
  (CommutativeRing.ofNat 7: Int) == 7 ∧ CommutativeRing.pow (-2: Int) 3 == -8 ∧ Int.pow 5 0 == 1
