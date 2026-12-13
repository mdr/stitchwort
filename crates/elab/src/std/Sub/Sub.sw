--| What every `Sub` and `Neg` instance satisfies, proved once from the
--| interfaces' laws (`addSub`, and `addNeg` with `Add`'s): a new instance
--| gets all of these for its two proofs.
-- (docs/proposals/subtraction.md §4; SW-5539)

-- Sub

--| Adding zero on the right changes nothing.
theorem Sub.addZero ∀ [auto sub: Sub a] (x: a): x + Add.zero = x := Eq.trans (Add.comm x Add.zero) (Add.zeroAdd x)

--| The first two of three summands swap.
theorem Sub.addLeftComm ∀ [auto sub: Sub a] (x y z: a): x + (y + z) = y + (x + z) := calc x + (y + z)
  _ = x + y + z := (Add.assoc x y z).flipped
  _ = y + x + z := Eq.cong (t => t + z) (Add.comm x y)
  _ = y + (x + z) := Add.assoc y x z

--| A number minus itself is zero.
theorem Sub.subSelf ∀ [auto sub: Sub a] (x: a): x - x = Add.zero := calc x - x
  _ = Add.zero + x - x := Eq.cong (t => t - x) (Add.zeroAdd x).flipped
  _ = Add.zero := Sub.addSub Add.zero x

--| Subtracting zero changes nothing.
theorem Sub.subZero ∀ [auto sub: Sub a] (x: a): x - Add.zero = x := calc x - Add.zero
  _ = x + Add.zero - Add.zero := Eq.cong (t => t - Add.zero) (Sub.addZero x).flipped
  _ = x := Sub.addSub x Add.zero

--| Subtracting the first summand leaves the second.
theorem Sub.addSubLeft ∀ [auto sub: Sub a] (x y: a): (y + x) - y = x := calc y + x - y
  _ = x + y - y := Eq.cong (t => t - y) (Add.comm y x)
  _ = x := Sub.addSub x y

--| The same number added to both sides can be cancelled.
theorem Sub.addCancel ∀ [auto sub: Sub a] (x y z: a) (h: x + z = y + z): x = y := calc x
  _ = x + z - z := (Sub.addSub x z).flipped
  _ = y + z - z := Eq.cong (t => t - z) h
  _ = y := Sub.addSub y z

-- Neg

--| Adding `y` and then `-y` gives back `x`.
theorem Neg.addNegCancel ∀ [auto neg: Neg a] (x y: a): x + y + -y = x := calc x + y + -y
  _ = x + (y + -y) := Add.assoc x y (-y)
  _ = x + Add.zero := Eq.cong (t => x + t) (Neg.addNeg y)
  _ = x := Sub.addZero x

--| Subtracting is adding the negative (so `Sub`'s field is never defined this way).
theorem Neg.subEqAddNeg ∀ [auto neg: Neg a] (x y: a): x - y = x + -y := calc x - y
  _ = x + -y + y - y :=
    Eq.cong
      (t => t - y)
      (calc x
        _ = x + Add.zero := (Sub.addZero x).flipped
        _ = x + (-y + y) := Eq.cong (t => x + t) (Eq.trans (Add.comm (-y) y) (Neg.addNeg y)).flipped
        _ = x + -y + y := (Add.assoc x (-y) y).flipped)
  _ = x + -y := Sub.addSub (x + -y) y

--| Subtracting and adding back the same number gives back the start.
theorem Neg.subAdd ∀ [auto neg: Neg a] (x y: a): (x - y) + y = x := calc x - y + y
  _ = x + -y + y := Eq.cong (t => t + y) (Neg.subEqAddNeg x y)
  _ = x + (-y + y) := Add.assoc x (-y) y
  _ = x + Add.zero := Eq.cong (t => x + t) (Eq.trans (Add.comm (-y) y) (Neg.addNeg y))
  _ = x := Sub.addZero x

--| A number that adds to `x` to make zero is `-x`.
theorem Neg.negOfAddEqZero ∀ [auto neg: Neg a] (x y: a) (h: x + y = Add.zero): y = -x := calc y
  _ = Add.zero + y := (Add.zeroAdd y).flipped
  _ = x + -x + y := Eq.cong (t => t + y) (Neg.addNeg x).flipped
  _ = x + (-x + y) := Add.assoc x (-x) y
  _ = x + (y + -x) := Eq.cong (t => x + t) (Add.comm (-x) y)
  _ = x + y + -x := (Add.assoc x y (-x)).flipped
  _ = Add.zero + -x := Eq.cong (t => t + -x) h
  _ = -x := Add.zeroAdd (-x)

--| Negating twice gives back the number.
theorem Neg.negNeg ∀ [auto neg: Neg a] (x: a): -(-x) = x :=
  (Neg.negOfAddEqZero (-x) x (Eq.trans (Add.comm (-x) x) (Neg.addNeg x))).flipped

--| Zero negated is zero.
theorem Neg.negZero ∀ [auto neg: Neg a]: -(Add.zero: a) = Add.zero :=
  (Neg.negOfAddEqZero Add.zero Add.zero (Add.zeroAdd Add.zero)).flipped

--| Negating a sum negates each summand.
theorem Neg.negAdd ∀ [auto neg: Neg a] (x y: a): -(x + y) = -x + -y :=
  (Neg.negOfAddEqZero
    (x + y)
    (-x + -y)
    (calc x + y + (-x + -y)
      _ = x + (y + (-x + -y)) := Add.assoc x y (-x + -y)
      _ = x + (-x + (y + -y)) := Eq.cong (t => x + t) (Sub.addLeftComm y (-x) (-y))
      _ = x + (-x + Add.zero) := Eq.cong (t => x + (-x + t)) (Neg.addNeg y)
      _ = x + -x := Eq.cong (t => x + t) (Sub.addZero (-x))
      _ = Add.zero := Neg.addNeg x)).flipped
