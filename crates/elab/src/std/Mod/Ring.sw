--| The ring laws of `Mod n`: multiplying commutes and distributes over adding,
--| `Mod.ofNat` respects `+`, `*` and powers, and the laws of [`Mod.pow`].
-- A file of its own, apart from Mod.sw, so that programs using `Mod`'s
-- operations don't check these.

--| Multiplying modulo n commutes (Lean's `mul_comm`).
theorem Mod.mulComm ∀ [n: Nat] (i j: Mod n): i * j = j * i :=
  Mod.ext
    (i * j)
    (j * i)
    (calc (i.mul j).value
      _ = (i.value * j.value) % Mod.size n := Mod.valueMul i j
      _ = (j.value * i.value) % Mod.size n := Eq.cong (t => t % Mod.size n) (Nat.mulComm i.value j.value)
      _ = (j.mul i).value := (Mod.valueMul j i).flipped)

--| Multiplying distributes over adding, from the left (Lean's `mul_add`).
theorem Mod.mulAdd ∀ [n: Nat] (i j k: Mod n): i * (j + k) = i * j + i * k :=
  Mod.ext
    (i * (j + k))
    (i * j + i * k)
    (calc (i.mul (j.add k)).value
      _ = (i.value * (j.add k).value) % Mod.size n := Mod.valueMul i (Mod.add j k)
      _ = (i.value * ((j.value + k.value) % Mod.size n)) % Mod.size n :=
        Eq.cong (t => (i.value * t) % Mod.size n) (Mod.valueAdd j k)
      _ = (i.value * (j.value + k.value)) % Mod.size n := Nat.mulModMod i.value (j.value + k.value) (Mod.size n)
      _ = (i.value * j.value + i.value * k.value) % Mod.size n :=
        Eq.cong (t => t % Mod.size n) (Nat.mulDistribLeft i.value j.value k.value)
      _ = ((i.value * j.value) % Mod.size n + i.value * k.value) % Mod.size n :=
        Eq.flipped (Nat.modAddMod (i.value * j.value) (i.value * k.value) (Mod.size n))
      _ = ((i.value * j.value) % Mod.size n + (i.value * k.value) % Mod.size n) % Mod.size n :=
        Eq.flipped (Nat.addModMod ((i.value * j.value) % Mod.size n) (i.value * k.value) (Mod.size n))
      _ = ((i.mul j).value + (i.value * k.value) % Mod.size n) % Mod.size n :=
        Eq.cong (t => (t + (i.value * k.value) % Mod.size n) % Mod.size n) (Mod.valueMul i j).flipped
      _ = ((i.mul j).value + (i.mul k).value) % Mod.size n :=
        Eq.cong (t => ((i.mul j).value + t) % Mod.size n) (Mod.valueMul i k).flipped
      _ = ((i.mul j).add (i.mul k)).value := Eq.flipped (Mod.valueAdd (Mod.mul i j) (Mod.mul i k)))

--| Multiplying distributes over adding, from the right (Lean's `add_mul`).
theorem Mod.addMul ∀ [n: Nat] (i j k: Mod n): (i + j) * k = i * k + j * k := calc (i + j) * k
  _ = k * (i + j) := Mod.mulComm (i + j) k
  _ = k * i + k * j := Mod.mulAdd k i j
  _ = i * k + k * j := Eq.cong (t => t + k * j) (Mod.mulComm k i)
  _ = i * k + j * k := Eq.cong (t => i * k + t) (Mod.mulComm k j)

--| Multiplying by 0 gives 0 (Lean's `mul_zero`).
theorem Mod.mulZero ∀ [n: Nat] (i: Mod n): i * Mod.zero = Mod.zero :=
  Mod.ext
    (i * Mod.zero)
    Mod.zero
    (calc (i.mul Mod.zero).value
      _ = (i.value * 0) % Mod.size n := Mod.valueMul i Mod.zero
      _ = 0 % Mod.size n := Eq.cong (t => t % Mod.size n) (Nat.mulZero i.value)
      _ = 0 := Nat.modSmall 0 (Mod.size n) (Mod.zero: Mod n).isLt)

--| 0 times anything is 0 (Lean's `zero_mul`).
theorem Mod.zeroMul ∀ [n: Nat] (i: Mod n): Mod.zero * i = Mod.zero := Eq.trans (Mod.mulComm Mod.zero i) (Mod.mulZero i)

--| A negated factor negates the product (Lean's `mul_neg`).
-- Both sides add to `i * j` to give 0.
theorem Mod.mulNeg ∀ [n: Nat] (i j: Mod n): i * (-j) = -(i * j) :=
  let cancels: Mod.add (Mod.mul i (Mod.neg j)) (Mod.mul i j) = Mod.zero := calc (i.mul j.neg).add (i.mul j)
    _ = i.mul (j.neg.add j) := Eq.flipped (Mod.mulAdd i (Mod.neg j) j)
    _ = i.mul Mod.zero := Eq.cong (t => Mod.mul i t) (Eq.trans (Mod.addComm (Mod.neg j) j) (Mod.addNeg j))
    _ = Mod.zero := Mod.mulZero i
  calc i.mul j.neg
    _ = (i.mul j.neg).add Mod.zero := Eq.flipped (Mod.addZero (Mod.mul i (Mod.neg j)))
    _ = (i.mul j.neg).add ((i.mul j).add (i.mul j).neg) :=
      Eq.cong (t => Mod.add (Mod.mul i (Mod.neg j)) t) (Mod.addNeg (Mod.mul i j)).flipped
    _ = ((i.mul j.neg).add (i.mul j)).add (i.mul j).neg :=
      Eq.flipped (Mod.addAssoc (Mod.mul i (Mod.neg j)) (Mod.mul i j) (Mod.neg (Mod.mul i j)))
    _ = Mod.zero.add (i.mul j).neg := Eq.cong (t => Mod.add t (Mod.neg (Mod.mul i j))) cancels
    _ = (i.mul j).neg := Mod.zeroAdd (Mod.neg (Mod.mul i j))

--| Wrapping a sum is adding the wrapped numbers (Lean's `Nat.cast_add`).
theorem Mod.ofNatAdd ∀ [n: Nat] (x y: Nat): (Mod.ofNat (x + y): Mod n) = Mod.ofNat x + Mod.ofNat y :=
  Mod.ext
    (Mod.ofNat (x + y))
    (Mod.ofNat x + Mod.ofNat y)
    (Eq.flipped
      (calc ((Mod.ofNat x: Mod n).add (Mod.ofNat y)).value
        _ = ((Mod.ofNat x: Mod n).value + (Mod.ofNat y: Mod n).value) % Mod.size n :=
          Mod.valueAdd (Mod.ofNat x: Mod n) (Mod.ofNat y)
        _ = (x % Mod.size n + y % Mod.size n) % Mod.size n := byComputing
        _ = (x + y % Mod.size n) % Mod.size n := Nat.modAddMod x (y % Mod.size n) (Mod.size n)
        _ = (x + y) % Mod.size n := Nat.addModMod x y (Mod.size n)
        _ = (Mod.ofNat (x + y): Mod n).value := byComputing))

--| Wrapping a sum over a list is summing the wrapped numbers: the sum version of
--| [`Mod.ofNatAdd`].
theorem Mod.ofNatSumBy ∀ [n: Nat] (xs: List a) (f: a → Nat):
    (Mod.ofNat (xs.sumBy f): Mod n) = xs.sumBy (x => Mod.ofNat (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc (Mod.ofNat ([x, ..xs].sumBy f): Mod n)
        _ = Mod.ofNat (f x + xs.sumBy f) := Eq.cong Mod.ofNat (List.sumByCons xs x f)
        _ = Mod.ofNat (f x) + Mod.ofNat (xs.sumBy f) := Mod.ofNatAdd (f x) (xs.sumBy f)
        _ = Mod.ofNat (f x) + xs.sumBy (x => Mod.ofNat (f x)) :=
          Eq.cong (t => Mod.ofNat (f x) + t) (Mod.ofNatSumBy xs f)
        _ = [x, ..xs].sumBy (x => Mod.ofNat (f x)) := Eq.flipped (List.sumByCons xs x (x => Mod.ofNat (f x)))

--| Wrapping a product is multiplying the wrapped numbers (Lean's `Nat.cast_mul`).
theorem Mod.ofNatMul ∀ [n: Nat] (x y: Nat): (Mod.ofNat (x * y): Mod n) = Mod.ofNat x * Mod.ofNat y :=
  Mod.ext
    (Mod.ofNat (x * y))
    (Mod.ofNat x * Mod.ofNat y)
    (Eq.flipped
      (calc ((Mod.ofNat x: Mod n).mul (Mod.ofNat y)).value
        _ = ((Mod.ofNat x: Mod n).value * (Mod.ofNat y: Mod n).value) % Mod.size n :=
          Mod.valueMul (Mod.ofNat x: Mod n) (Mod.ofNat y)
        _ = (x % Mod.size n * (y % Mod.size n)) % Mod.size n := byComputing
        _ = (x * (y % Mod.size n)) % Mod.size n := Nat.modMulMod x (y % Mod.size n) (Mod.size n)
        _ = (x * y) % Mod.size n := Nat.mulModMod x y (Mod.size n)
        _ = (Mod.ofNat (x * y): Mod n).value := byComputing))

--| A number wraps to 0 exactly when the size divides it (Lean's
--| `ZMod.natCast_eq_zero_iff`).
theorem Mod.ofNatEqZero ∀ [n: Nat] (x: Nat): (Mod.ofNat x: Mod n) = Mod.zero ↔ Nat.divides (Mod.size n) x := {
  forward = h =>
    Eq.trans (Nat.dividesMod (Mod.size n) x) (Nat.decEq (x % Mod.size n) 0 |> .complete (Eq.cong (.value) h)),
  backward = h =>
    Mod.ext
      (Mod.ofNat x)
      Mod.zero
      ((Nat.decEq (x % Mod.size n) 0).sound (Eq.trans (Nat.dividesMod (Mod.size n) x).flipped h))
}

-- The laws of [`Mod.pow`]. It squares the base and halves the exponent, so
-- `Mod.powSucc`, which hides that, comes first and the rest follow by
-- induction on the exponent.

--| One step of the repeated squaring, for a positive exponent.
theorem Mod.powHalves ∀ [n: Nat]
    (base: Mod n) (e: Nat)
    (some: Nat.leq e 0 = False):
    Mod.pow base e
      = (if e % 2 == 1 then Mod.mul base (Mod.pow (Mod.mul base base) (e / 2))
         else Mod.pow (Mod.mul base base) (e / 2)) :=
  rewrite Mod.pow.unfold base e, some

--| An even power is a power of the square.
theorem Mod.powEven ∀ [n: Nat]
    (base: Mod n) (e: Nat)
    (even: e % 2 = 0):
    Mod.pow base e = Mod.pow (Mod.mul base base) (e / 2) :=
  match some: Nat.leq e 0 with
    | True =>
      rewrite (arithmetic [some.read]: e = 0) then Eq.trans (Mod.powZero base) (Mod.powZero (Mod.mul base base)).flipped
    | False => rewrite Mod.powHalves base e some, even

--| An odd power is the base times a power of the square.
theorem Mod.powOdd ∀ [n: Nat]
    (base: Mod n) (e: Nat)
    (odd: e % 2 = 1):
    Mod.pow base e = Mod.mul base (Mod.pow (Mod.mul base base) (e / 2)) :=
  match some: Nat.leq e 0 with
    | True => Void.impossible (arithmetic [odd, some.read])
    | False => rewrite Mod.powHalves base e some, odd

--| [`Mod.powSucc`] with the exponent written `Succ e`.
-- By strong induction on `e`. An even `e` makes `Succ e` odd, and both sides
-- are the base times a power of the square. An odd `e` makes `Succ e` even:
-- the induction at the square peels one `base * base`, which reassociates.
theorem Mod.powSuccStep ∀ [n: Nat] (base: Mod n) (e: Nat): Mod.pow base (Succ e) = Mod.mul base (Mod.pow base e)
    decreasing e
:=
  let split: e = e / 2 * 2 + e % 2 := Nat.divModEq e 2
  match parity: e % 2 with
    | Zero =>
      let shape: Succ e = e / 2 * 2 + 1 := arithmetic [split, parity]
      let odd: Succ e % 2 = 1 := Nat.modUnique (Succ e) 2 (e / 2) 1 byComputing shape
      let halved: Succ e / 2 = e / 2 := Nat.divUnique (Succ e) 2 (e / 2) 1 byComputing shape
      calc Mod.pow base (Succ e)
        _ = base.mul (Mod.pow (base.mul base) (Succ e / 2)) := Mod.powOdd base (Succ e) odd
        _ = base.mul (Mod.pow (base.mul base) (e / 2)) :=
          Eq.cong (t => Mod.mul base (Mod.pow (Mod.mul base base) t)) halved
        _ = base.mul (Mod.pow base e) := Eq.cong (t => Mod.mul base t) (Mod.powEven base e parity).flipped
    | Succ rest =>
      let below: e % 2 < 2 := Nat.modLt e 2
      let one: e % 2 = 1 := arithmetic [below, parity]
      let shape: Succ e = Succ (e / 2) * 2 + 0 := arithmetic [split, one]
      let even: Succ e % 2 = 0 := Nat.modUnique (Succ e) 2 (Succ (e / 2)) 0 byComputing shape
      let halved: Succ e / 2 = Succ (e / 2) := Nat.divUnique (Succ e) 2 (Succ (e / 2)) 0 byComputing shape
      let some: Nat.leq e 0 = False := Nat.leqFalseOfLess 0 e (arithmetic [split, one])
      let step := Mod.powSuccStep (Mod.mul base base) (e / 2) [decreasing := Nat.halfLess e some]
      calc Mod.pow base (Succ e)
        _ = Mod.pow (base.mul base) (Succ e / 2) := Mod.powEven base (Succ e) even
        _ = Mod.pow (base.mul base) (Succ (e / 2)) := Eq.cong (t => Mod.pow (Mod.mul base base) t) halved
        _ = (base.mul base).mul (Mod.pow (base.mul base) (e / 2)) := step
        _ = base.mul (base.mul (Mod.pow (base.mul base) (e / 2))) :=
          Mod.mulAssoc base base (Mod.pow (Mod.mul base base) (e / 2))
        _ = base.mul (Mod.pow base e) := Eq.cong (t => Mod.mul base t) (Mod.powOdd base e one).flipped

--| One more factor of the base (Lean's `pow_succ'`).
theorem Mod.powSucc ∀ [n: Nat] (base: Mod n) (e: Nat): Mod.pow base (e + 1) = base * Mod.pow base e :=
  Eq.trans (Eq.cong (t => Mod.pow base t) (Nat.addOne e)) (Mod.powSuccStep base e)

--| The first power is the base (Lean's `pow_one`).
theorem Mod.powOne ∀ [n: Nat] (base: Mod n): Mod.pow base 1 = base := calc Mod.pow base 1
  _ = base.mul (Mod.pow base 0) := Mod.powSuccStep base 0
  _ = base.mul Mod.one := Eq.cong (t => Mod.mul base t) (Mod.powZero base)
  _ = base := Mod.mulOne base

--| Adding exponents multiplies powers (Lean's `pow_add`).
theorem Mod.powAdd ∀ [n: Nat] (base: Mod n) (e f: Nat): Mod.pow base (e + f) = Mod.pow base e * Mod.pow base f :=
  match e with
    | Zero =>
      calc Mod.pow base (0 + f)
        _ = Mod.pow base f := byComputing
        _ = Mod.one.mul (Mod.pow base f) := Eq.flipped (Mod.oneMul (Mod.pow base f))
        _ = (Mod.pow base 0).mul (Mod.pow base f) :=
          Eq.cong (t => Mod.mul t (Mod.pow base f)) (Mod.powZero base).flipped
    | Succ e =>
      calc Mod.pow base (Succ e + f)
        _ = Mod.pow base (Succ (e + f)) := byComputing
        _ = base.mul (Mod.pow base (e + f)) := Mod.powSuccStep base (e + f)
        _ = base.mul ((Mod.pow base e).mul (Mod.pow base f)) := Eq.cong (t => Mod.mul base t) (Mod.powAdd base e f)
        _ = (base.mul (Mod.pow base e)).mul (Mod.pow base f) :=
          Eq.flipped (Mod.mulAssoc base (Mod.pow base e) (Mod.pow base f))
        _ = (Mod.pow base (Succ e)).mul (Mod.pow base f) :=
          Eq.cong (t => Mod.mul t (Mod.pow base f)) (Mod.powSuccStep base e).flipped

--| Multiplying exponents raises a power to a power (Lean's `pow_mul`).
theorem Mod.powMul ∀ [n: Nat] (base: Mod n) (e f: Nat): Mod.pow base (e * f) = Mod.pow (Mod.pow base e) f :=
  match f with
    | Zero =>
      calc Mod.pow base (e * 0)
        _ = Mod.pow base 0 := Eq.cong (t => Mod.pow base t) (Nat.mulZero e)
        _ = Mod.one := Mod.powZero base
        _ = Mod.pow (Mod.pow base e) 0 := Eq.flipped (Mod.powZero (Mod.pow base e))
    | Succ f =>
      calc Mod.pow base (e * Succ f)
        _ = Mod.pow base (e + e * f) := Eq.cong (t => Mod.pow base t) (Nat.mulSucc e f)
        _ = (Mod.pow base e).mul (Mod.pow base (e * f)) := Mod.powAdd base e (e * f)
        _ = (Mod.pow base e).mul (Mod.pow (Mod.pow base e) f) :=
          Eq.cong (t => Mod.mul (Mod.pow base e) t) (Mod.powMul base e f)
        _ = Mod.pow (Mod.pow base e) (Succ f) := Eq.flipped (Mod.powSuccStep (Mod.pow base e) f)

--| `(i * j) * (k * l)` regrouped as `(i * k) * (j * l)`.
theorem Mod.mulMulMulComm ∀ [n: Nat]
    (i j k l: Mod n):
    Mod.mul (Mod.mul i j) (Mod.mul k l) = Mod.mul (Mod.mul i k) (Mod.mul j l) :=
  calc (i.mul j).mul (k.mul l)
    _ = i.mul (j.mul (k.mul l)) := Mod.mulAssoc i j (Mod.mul k l)
    _ = i.mul ((j.mul k).mul l) := Eq.cong (t => Mod.mul i t) (Mod.mulAssoc j k l).flipped
    _ = i.mul ((k.mul j).mul l) := Eq.cong (t => Mod.mul i (Mod.mul t l)) (Mod.mulComm j k)
    _ = i.mul (k.mul (j.mul l)) := Eq.cong (t => Mod.mul i t) (Mod.mulAssoc k j l)
    _ = (i.mul k).mul (j.mul l) := Eq.flipped (Mod.mulAssoc i k (Mod.mul j l))

--| A power of a product is the product of the powers (Lean's `mul_pow`).
theorem Mod.mulPow ∀ [n: Nat] (i j: Mod n) (e: Nat): Mod.pow (i * j) e = Mod.pow i e * Mod.pow j e := match e with
  | Zero =>
    calc Mod.pow (i.mul j) 0
      _ = Mod.one := Mod.powZero (Mod.mul i j)
      _ = Mod.one.mul Mod.one := Eq.flipped (Mod.oneMul Mod.one)
      _ = (Mod.pow i 0).mul Mod.one := Eq.cong (t => Mod.mul t Mod.one) (Mod.powZero i).flipped
      _ = (Mod.pow i 0).mul (Mod.pow j 0) := Eq.cong (t => Mod.mul (Mod.pow i 0) t) (Mod.powZero j).flipped
  | Succ e =>
    calc Mod.pow (i.mul j) (Succ e)
      _ = (i.mul j).mul (Mod.pow (i.mul j) e) := Mod.powSuccStep (Mod.mul i j) e
      _ = (i.mul j).mul ((Mod.pow i e).mul (Mod.pow j e)) := Eq.cong (t => Mod.mul (Mod.mul i j) t) (Mod.mulPow i j e)
      _ = (i.mul (Mod.pow i e)).mul (j.mul (Mod.pow j e)) := Mod.mulMulMulComm i j (Mod.pow i e) (Mod.pow j e)
      _ = (Mod.pow i (Succ e)).mul (j.mul (Mod.pow j e)) :=
        Eq.cong (t => Mod.mul t (Mod.mul j (Mod.pow j e))) (Mod.powSuccStep i e).flipped
      _ = (Mod.pow i (Succ e)).mul (Mod.pow j (Succ e)) :=
        Eq.cong (t => Mod.mul (Mod.pow i (Succ e)) t) (Mod.powSuccStep j e).flipped

--| Every power of 1 is 1 (Lean's `one_pow`).
theorem Mod.onePow ∀ [n: Nat] (e: Nat): Mod.pow (Mod.one: Mod n) e = Mod.one := match e with
  | Zero => Mod.powZero (Mod.one: Mod n)
  | Succ e =>
    calc Mod.pow (Mod.one: Mod n) (Succ e)
      _ = Mod.one.mul (Mod.pow Mod.one e) := Mod.powSuccStep (Mod.one: Mod n) e
      _ = Mod.pow Mod.one e := Mod.oneMul (Mod.pow (Mod.one: Mod n) e)
      _ = Mod.one := Mod.onePow e

--| Wrapping a power is the power of the wrapped number (Lean's `Nat.cast_pow`).
theorem Mod.ofNatPow ∀ [n: Nat] (x e: Nat): (Mod.ofNat (Nat.pow x e): Mod n) = Mod.pow (Mod.ofNat x) e := match e with
  | Zero => Eq.flipped (Mod.powZero (Mod.ofNat x: Mod n))
  | Succ e =>
    calc (Mod.ofNat (Nat.pow x (Succ e)): Mod n)
      _ = Mod.ofNat (x * Nat.pow x e) := Eq.cong (t => (Mod.ofNat t: Mod n)) (Nat.powSucc x e)
      _ = (Mod.ofNat x).mul (Mod.ofNat (Nat.pow x e)) := Mod.ofNatMul x (Nat.pow x e)
      _ = (Mod.ofNat x).mul (Mod.pow (Mod.ofNat x) e) := Eq.cong (t => Mod.mul (Mod.ofNat x) t) (Mod.ofNatPow x e)
      _ = Mod.pow (Mod.ofNat x) (Succ e) := Eq.flipped (Mod.powSuccStep (Mod.ofNat x: Mod n) e)

--| What adds to `j` to give 0 is `-j`.
theorem Mod.eqNegOfAddEqZero ∀ [n: Nat] (i j: Mod n) (h: i + j = Mod.zero): i = -j := calc i
  _ = i + Mod.zero := Eq.flipped (Mod.addZero i)
  _ = i + (j + -j) := Eq.cong (t => i + t) (Mod.addNeg j).flipped
  _ = (i + j) + -j := Eq.flipped (Mod.addAssoc i j (-j))
  _ = Mod.zero + -j := Eq.cong (t => t + -j) h
  _ = -j := Mod.zeroAdd (-j)

--| `(i + 1) * (i - 1) = i * i - 1`, with the subtraction written as adding `-1`.
theorem Mod.mulSelfSubOne ∀ [n: Nat] (i: Mod n): (i + Mod.one) * (i + -Mod.one) = i * i + -Mod.one := calc (i + Mod.one)
  * (i + -Mod.one)
  _ = i * (i + -Mod.one) + Mod.one * (i + -Mod.one) := Mod.addMul i Mod.one (i + -Mod.one)
  _ = (i * i + i * -Mod.one) + (i + -Mod.one) :=
    Eq.cong2 Mod.add (Mod.mulAdd i i (-Mod.one)) (Mod.oneMul (i + -Mod.one))
  _ = (i * i + -i) + (i + -Mod.one) :=
    Eq.cong (t => (i * i + t) + (i + -Mod.one)) (Eq.trans (Mod.mulNeg i Mod.one) (Eq.cong Mod.neg (Mod.mulOne i)))
  _ = i * i + (-i + (i + -Mod.one)) := Mod.addAssoc (i * i) (-i) (i + -Mod.one)
  _ = i * i + ((-i + i) + -Mod.one) := Eq.cong (t => i * i + t) (Mod.addAssoc (-i) i (-Mod.one)).flipped
  _ = i * i + (Mod.zero + -Mod.one) :=
    Eq.cong (t => i * i + (t + -Mod.one)) (Eq.trans (Mod.addComm (-i) i) (Mod.addNeg i))
  _ = i * i + -Mod.one := Eq.cong (t => i * i + t) (Mod.zeroAdd (-Mod.one))

--| If `x * y = 1` then `y ^ e * x ^ e = 1`: powers of inverses are inverses.
theorem Mod.powMulInv ∀ [n: Nat] (x y: Mod n) (h: x * y = Mod.one) (e: Nat): Mod.pow y e * Mod.pow x e = Mod.one :=
  calc Mod.pow y e * Mod.pow x e
    _ = Mod.pow x e * Mod.pow y e := Mod.mulComm (Mod.pow y e) (Mod.pow x e)
    _ = Mod.pow (x * y) e := (Mod.mulPow x y e).flipped
    _ = Mod.pow Mod.one e := Eq.cong (t => Mod.pow t e) h
    _ = Mod.one := Mod.onePow e

--| If `x * y = 1` then `x ^ e * y ^ e = 1`.
theorem Mod.powInvMul ∀ [n: Nat] (x y: Mod n) (h: x * y = Mod.one) (e: Nat): Mod.pow x e * Mod.pow y e = Mod.one :=
  Eq.trans (Mod.mulComm (Mod.pow x e) (Mod.pow y e)) (Mod.powMulInv x y h e)

test "mod: pow laws on a small modulus" :=
  Mod.pow (Mod.ofNat 3: Mod 100) 13 == Mod.pow (Mod.ofNat 3) 6 * Mod.pow (Mod.ofNat 3) 7
    ∧ Mod.pow (Mod.ofNat 3: Mod 100) 12 == Mod.pow (Mod.pow (Mod.ofNat 3) 3) 4
    ∧ (Mod.ofNat (Nat.pow 7 5): Mod 100) == Mod.pow (Mod.ofNat 7) 5

test "mod: sum of wrapped numbers and powers of an inverse" :=
  (Mod.ofNat ([1, 2, 3].sumBy (x => x * 40)): Mod 7) == [1, 2, 3].sumBy (x => Mod.ofNat (x * 40))
    ∧ Mod.pow (Mod.ofNat 9: Mod 17) 5 * Mod.pow (Mod.ofNat 2) 5 == Mod.one
