--| `Mod p` is a field when `p` is prime: every nonzero number has an inverse
--| ([`Mod.invPrime`]), so there are no zero divisors and nonzero factors
--| cancel. Fermat's little theorem ([`Mod.powPrimeSubOne`]), and
--| [`Mod.powGcd`], which holds in any modulus.

--| Bézout's coefficient of `i.value` is an inverse when the gcd is 1.
theorem Mod.mulOfIntBezout ∀ [n: Nat]
    (i: Mod n)
    (coprime: (Nat.extendedGcd i.value (Mod.size n)).gcd = 1):
    i * Mod.ofInt (Nat.extendedGcd i.value (Mod.size n)).left = Mod.one :=
  let size := Mod.size n
  let b := Nat.extendedGcd i.value size
  let r := Int.modNat b.left size
  let q := b.left / size.toInt
  let bezout: b.left * i.value.toInt + b.right * size.toInt = 1 :=
    rewrite <- Nat.extendedGcdGcd i.value size, coprime at (Nat.extendedGcdBezout i.value size)
  let split: size.toInt * q + r.toInt = b.left := Int.divAddModNat b.left size [ok := Mod.sizeNeZero n]
  let key: (i.value * r).toInt = 1 + size.toInt * (-(b.right + q * i.value.toInt)) :=
    algebra [bezout, i.value.toInt * split]
  Mod.ext
    (i * Mod.ofInt b.left)
    Mod.one
    (calc (i.mul (Mod.ofInt b.left)).value
      _ = (i.value * (Mod.ofInt b.left: Mod n).value) % size := Mod.valueMul i (Mod.ofInt b.left)
      _ = (i.value * r) % size := Eq.cong (t => (i.value * t) % size) (Mod.valueOfInt b.left)
      _ = Int.modNat (i.value * r).toInt size := byComputing
      _ = Int.modNat (1 + size.toInt * (-(b.right + q * i.value.toInt))) size := Eq.cong (t => Int.modNat t size) key
      _ = Int.modNat 1 size := Int.modNatAddMulInt 1 size (-(b.right + q * i.value.toInt))
      _ = (Mod.one: Mod n).value := byComputing)

--| What [`Mod.inv`] gives is an inverse: `i * j = 1`, in any modulus.
theorem Mod.invSome ∀ [n: Nat] (i j: Mod n) (h: Mod.inv i = Some j): i * j = Mod.one :=
  match coprime: (Nat.extendedGcd i.value (Mod.size n)).gcd == 1 with
    | True =>
      let found: Mod.ofInt (Nat.extendedGcd i.value (Mod.size n)).left = j := Option.someInjective h
      rewrite <- found then Mod.mulOfIntBezout i coprime.read

--| The power of an inverse is the inverse of the power: if [`Mod.inv`] gives
--| `y` for `x`, then `x ^ e * y ^ e = 1`.
theorem Mod.powInvSome ∀ [n: Nat] (x y: Mod n) (h: Mod.inv x = Some y) (e: Nat): Mod.pow x e * Mod.pow y e = Mod.one :=
  Mod.powInvMul x y (Mod.invSome x y h) e

--| [`Mod.inv`] finds an inverse exactly when `i` and the size have no common
--| factor.
theorem Mod.invIsSome ∀ [n: Nat] (i: Mod n): (Mod.inv i).isSome = (Nat.gcd i.value (Mod.size n) == 1) :=
  rewrite <- Nat.extendedGcdGcd i.value (Mod.size n) then
    match (Nat.extendedGcd i.value (Mod.size n)).gcd == 1 with
      | True => byComputing
      | False => byComputing

--| A prime modulus has as many numbers as it says.
theorem Mod.sizePrime ∀ [p: Nat] (prime: Nat.Prime p): Mod.size p = p := arithmetic [prime.left]

--| A number other than 0 has a value other than 0.
theorem Mod.valueNeZero ∀ [n: Nat] (i: Mod n) (nonzero: i ≠ Mod.zero): i.value ≠ 0 := zero =>
  nonzero (Mod.ext i Mod.zero zero)

--| Every number other than 0 has an inverse when `p` is prime, and
--| [`Mod.inv`] finds it.
theorem Mod.invPrime ∀ [p: Nat]
    (prime: Nat.Prime p)
    (i: Mod p)
    (nonzero: i ≠ Mod.zero):
    ∃ (j: Mod p) => Mod.inv i = Some j ∧ i * j = Mod.one :=
  let below: i.value < p := rewrite <- Mod.sizePrime prime then i.isLt
  let positive: 1 ≤ i.value := arithmetic [Mod.valueNeZero i nonzero]
  let coprime: Nat.gcd i.value p = 1 := Nat.gcdPrime p i.value prime (Nat.dividesSmall p i.value positive below)
  let some: (Mod.inv i).isSome = True := rewrite Mod.invIsSome i, Mod.sizePrime prime, coprime
  -- `some` rules out `None`.
  match found: Mod.inv i with | Some j => (j, byComputing, Mod.invSome i j found)

--| An inverse from either side: `j * i = 1` as well.
theorem Mod.invPrimeLeft ∀ [p: Nat]
    (prime: Nat.Prime p)
    (i: Mod p)
    (nonzero: i ≠ Mod.zero):
    ∃ (j: Mod p) => j * i = Mod.one :=
  let (j, _, inverse) := Mod.invPrime prime i nonzero
  (j, Eq.trans (Mod.mulComm j i) inverse)

--| No zero divisors: a product is 0 only when a factor is, in a prime modulus.
theorem Mod.mulEqZero ∀ [p: Nat] (prime: Nat.Prime p) (i j: Mod p) (h: i * j = Mod.zero): i = Mod.zero ∨ j = Mod.zero :=
  if zero: i = Mod.zero then Inl zero
  else
    let (k, inverse) := Mod.invPrimeLeft prime i zero
    Inr
      (calc j
        _ = Mod.one * j := Eq.flipped (Mod.oneMul j)
        _ = (k * i) * j := Eq.cong (t => t * j) inverse.flipped
        _ = k * (i * j) := Mod.mulAssoc k i j
        _ = k * Mod.zero := Eq.cong (t => k * t) h
        _ = Mod.zero := Mod.mulZero k)

--| A factor other than 0 cancels, in a prime modulus.
theorem Mod.mulCancelLeft ∀ [p: Nat]
    (prime: Nat.Prime p)
    (i j k: Mod p)
    (nonzero: i ≠ Mod.zero)
    (h: i * j = i * k):
    j = k :=
  let (l, inverse) := Mod.invPrimeLeft prime i nonzero
  calc j
    _ = Mod.one * j := Eq.flipped (Mod.oneMul j)
    _ = (l * i) * j := Eq.cong (t => t * j) inverse.flipped
    _ = l * (i * j) := Mod.mulAssoc l i j
    _ = l * (i * k) := Eq.cong (t => l * t) h
    _ = (l * i) * k := Eq.flipped (Mod.mulAssoc l i k)
    _ = Mod.one * k := Eq.cong (t => t * k) inverse
    _ = k := Mod.oneMul k

--| The only square roots of 1 are 1 and -1, in a prime modulus: `i * i - 1`
--| is `(i + 1) * (i - 1)`, and one factor is 0.
theorem Mod.squareEqOne ∀ [p: Nat] (prime: Nat.Prime p) (i: Mod p) (h: i * i = Mod.one): i = Mod.one ∨ i = -Mod.one :=
  let product: (i + Mod.one) * (i + -Mod.one) = Mod.zero := calc (i + Mod.one) * (i + -Mod.one)
    _ = i * i + -Mod.one := Mod.mulSelfSubOne i
    _ = Mod.one + -Mod.one := Eq.cong (t => t + -Mod.one) h
    _ = Mod.zero := Mod.addNeg Mod.one
  match Mod.mulEqZero prime (i + Mod.one) (i + -Mod.one) product with
    | Inl plus => Inr (Mod.eqNegOfAddEqZero i Mod.one plus)
    | Inr minus => Inl (Eq.trans (Mod.eqNegOfAddEqZero i (-Mod.one) minus) (Mod.negNeg Mod.one))

--| The numbers other than 0, from 1 up: `(Mod.nonzeros: List (Mod 5))` is
--| `[1, 2, 3, 4]`. Each once ([`Mod.distinctNonzeros`]), and exactly those
--| that aren't 0 ([`Mod.memNonzeros`]).
def Mod.nonzeros [n: Nat]: List (Mod n) := (List.range 1 (Mod.size n)).map (x => (Mod.ofNat x: Mod n))

test "Mod.nonzeros" :=
  (Mod.nonzeros: List (Mod 5)) == [Mod.ofNat 1, Mod.ofNat 2, Mod.ofNat 3, Mod.ofNat 4]
    ∧ (Mod.nonzeros: List (Mod 1)) == []

theorem Mod.memNonzeros ∀ [n: Nat] (x: Mod n): x ∈ Mod.nonzeros ↔ x ≠ Mod.zero := {
  forward = member zero =>
    let (y, inRange, same) := List.memMapElim (y => (Mod.ofNat y: Mod n)) x (List.range 1 (Mod.size n)) member
    let (low, high) := (List.memRange y 1 (Mod.size n)).forward inRange
    let value: x.value = y := calc x.value
      _ = (Mod.ofNat y: Mod n).value := Eq.cong (.value) same.flipped
      _ = y % Mod.size n := Mod.valueOfNat y
      _ = y := Nat.modSmall y (Mod.size n) high
    arithmetic [value, Eq.cong (.value) zero, low],
  backward = nonzero =>
    let inRange: x.value ∈ List.range 1 (Mod.size n) :=
      (List.memRange x.value 1 (Mod.size n)).backward (arithmetic [Mod.valueNeZero x nonzero], x.isLt)
    rewrite <- Mod.ofNatValue x then List.memMap (List.range 1 (Mod.size n)) x.value inRange (y => (Mod.ofNat y: Mod n))
}

theorem Mod.distinctNonzeros [n: Nat]: List.Distinct (Mod.nonzeros: List (Mod n)) :=
  List.distinctMapOn
    (x => (Mod.ofNat x: Mod n))
    (List.range 1 (Mod.size n))
    (List.distinctRange 1 (Mod.size n))
    (x y inX inY same =>
      calc x
        _ = x % Mod.size n :=
          Eq.flipped (Nat.modSmall x (Mod.size n) ((List.memRange x 1 (Mod.size n)).forward inX).right)
        _ = (Mod.ofNat x: Mod n).value := Eq.flipped (Mod.valueOfNat x)
        _ = (Mod.ofNat y: Mod n).value := Eq.cong (.value) same
        _ = y % Mod.size n := Mod.valueOfNat y
        _ = y := Nat.modSmall y (Mod.size n) ((List.memRange y 1 (Mod.size n)).forward inY).right)

theorem Mod.lengthNonzeros [n: Nat]: List.length (Mod.nonzeros: List (Mod n)) = Mod.size n - 1 :=
  rewrite List.lengthMap (List.range 1 (Mod.size n)) (x => (Mod.ofNat x: Mod n)) then List.lengthRange 1 (Mod.size n)

--| Multiplying every factor by `i` multiplies the product by a power of `i`.
theorem Mod.productMapMul ∀ [n: Nat]
    (i: Mod n)
    (xs: List (Mod n)):
    List.product (xs.map (x => i * x)) = Mod.pow i (List.length xs) * List.product xs :=
  match xs with
    | [] =>
      calc List.product ([]: List (Mod n))
        _ = Mod.one := byComputing
        _ = Mod.one * Mod.one := Eq.flipped (Mod.oneMul Mod.one)
        _ = Mod.pow i 0 * List.product ([]: List (Mod n)) := Eq.cong (t => t * Mod.one) (Mod.powZero i).flipped
    | [x, ..xs] =>
      calc List.product ([x, ..xs].map (x => i * x))
        _ = (i * x) * List.product (xs.map (x => i * x)) := List.productCons (i * x) (xs.map (x => i * x))
        _ = (i * x) * (Mod.pow i (List.length xs) * List.product xs) :=
          Eq.cong (t => (i * x) * t) (Mod.productMapMul i xs)
        _ = (i * Mod.pow i (List.length xs)) * (x * List.product xs) :=
          Mod.mulMulMulComm i x (Mod.pow i (List.length xs)) (List.product xs)
        _ = Mod.pow i (List.length xs + 1) * (x * List.product xs) :=
          Eq.cong (t => t * (x * List.product xs)) (Mod.powSucc i (List.length xs)).flipped
        _ = Mod.pow i (List.length [x, ..xs]) * List.product [x, ..xs] :=
          Eq.cong (t => Mod.pow i (List.length xs + 1) * t) (List.productCons x xs).flipped

--| In a prime modulus, the number 1 has value 1: the modulus is at least 2, so 1
--| isn't reduced to 0.
theorem Mod.valueOnePrime ∀ [p: Nat] (prime: Nat.Prime p): (Mod.one: Mod p).value = 1 := calc (Mod.one: Mod p).value
  _ = 1 % Mod.size p := Mod.valueOfNat 1
  _ = 1 := Nat.modSmall 1 (Mod.size p) (arithmetic [prime.left])

--| 1 isn't 0 in a prime modulus.
theorem Mod.oneNeZero ∀ [p: Nat] (prime: Nat.Prime p): (Mod.one: Mod p) ≠ Mod.zero := zero =>
  arithmetic [Mod.valueOnePrime prime, Eq.cong (.value) zero]

--| A product of numbers other than 0 isn't 0, in a prime modulus.
theorem Mod.productNeZero ∀ [p: Nat]
    (prime: Nat.Prime p)
    (xs: List (Mod p))
    (all: ∀ (x ∈ xs) => x ≠ Mod.zero):
    List.product xs ≠ Mod.zero :=
  match xs with
    | [] => Mod.oneNeZero prime
    | [x, ..xs] => zero =>
      match Mod.mulEqZero prime x (List.product xs) (Eq.trans (List.productCons x xs).flipped zero) with
        | Inl first => all x (Inl byComputing) first
        | Inr rest => Mod.productNeZero prime xs (y m => all y (Inr m)) rest

--| Multiplying by `i`, other than 0, takes the numbers other than 0 to
--| themselves, in another order.
theorem Mod.permMapMulNonzeros ∀ [p: Nat]
    (prime: Nat.Prime p)
    (i: Mod p)
    (nonzero: i ≠ Mod.zero):
    List.Perm (Mod.nonzeros.map (x => i * x)) Mod.nonzeros :=
  let (k, _, inverse) := Mod.invPrime prime i nonzero
  let distinct: List.Distinct (Mod.nonzeros.map (x => i * x)) :=
    List.distinctMap Mod.nonzeros Mod.distinctNonzeros (x => i * x) (x y same =>
      Mod.mulCancelLeft prime i x y nonzero same)
  let there: Mod.nonzeros.map (x => i * x) ⊆ Mod.nonzeros := y member =>
    let (x, inNonzeros, same) := List.memMapElim (x => i * x) y Mod.nonzeros member
    (Mod.memNonzeros y).backward (zero =>
      match Mod.mulEqZero prime i x (Eq.trans same zero) with
        | Inl first => nonzero first
        | Inr second => (Mod.memNonzeros x).forward inNonzeros second)
  let back: ∀ (x ∈ Mod.nonzeros) => x ∈ Mod.nonzeros.map (x => i * x) := x member =>
    let undo: i * (k * x) = x := calc i * (k * x)
      _ = (i * k) * x := Eq.flipped (Mod.mulAssoc i k x)
      _ = Mod.one * x := Eq.cong (t => t * x) inverse
      _ = x := Mod.oneMul x
    let notZero: k * x ≠ Mod.zero := zero =>
      (Mod.memNonzeros x).forward member
        (calc x
          _ = i * (k * x) := undo.flipped
          _ = i * Mod.zero := Eq.cong (t => i * t) zero
          _ = Mod.zero := Mod.mulZero i)
    rewrite <- undo then List.memMap Mod.nonzeros (k * x) ((Mod.memNonzeros (k * x)).backward notZero) (x => i * x)
  List.permOfSameMembers (Mod.nonzeros.map (x => i * x)) Mod.nonzeros distinct Mod.distinctNonzeros there back

--| Fermat's little theorem (Mathlib's `ZMod.pow_card_sub_one_eq_one`): `i ^ (p - 1)`
--| is 1 for every `i` other than 0, in a prime modulus `p`. Multiplying the numbers other than 0 by `i`
--| only reorders them ([`Mod.permMapMulNonzeros`]), so the product of them
--| all is `i ^ (p - 1)` times itself, and it isn't 0, so it cancels.
theorem Mod.powPrimeSubOne ∀ [p: Nat]
    (prime: Nat.Prime p)
    (i: Mod p)
    (nonzero: i ≠ Mod.zero):
    Mod.pow i (p - 1) = Mod.one :=
  let all := List.product (Mod.nonzeros: List (Mod p))
  let length: List.length (Mod.nonzeros: List (Mod p)) = p - 1 := rewrite Mod.lengthNonzeros
  let reordered: List.product (Mod.nonzeros.map (x => i * x)) = all :=
    List.productPerm Mod.mulComm (Mod.nonzeros.map (x => i * x)) Mod.nonzeros (Mod.permMapMulNonzeros prime i nonzero)
  let allNonzero: all ≠ Mod.zero :=
    Mod.productNeZero prime Mod.nonzeros (x member => (Mod.memNonzeros x).forward member)
  Mod.mulCancelLeft prime all
    (Mod.pow i (p - 1))
    Mod.one
    allNonzero
    (calc all * Mod.pow i (p - 1)
      _ = Mod.pow i (p - 1) * all := Mod.mulComm all (Mod.pow i (p - 1))
      _ = Mod.pow i (List.length (Mod.nonzeros: List (Mod p))) * all := Eq.cong (t => Mod.pow i t * all) length.flipped
      _ = List.product (Mod.nonzeros.map (x => i * x)) := Eq.flipped (Mod.productMapMul i Mod.nonzeros)
      _ = all := reordered
      _ = all * Mod.one := Eq.flipped (Mod.mulOne all))

--| If `i ^ e` and `i ^ f` are 1, so is `i ^ (e % f)`: one step of Euclid's
--| algorithm on the exponents.
theorem Mod.powMod ∀ [n: Nat]
    (i: Mod n) (e f: Nat)
    (he: Mod.pow i e = Mod.one)
    (hf: Mod.pow i f = Mod.one):
    Mod.pow i (e % f) = Mod.one :=
  let whole: Mod.pow i (e / f * f) = Mod.one := calc Mod.pow i (e / f * f)
    _ = Mod.pow i (f * (e / f)) := Eq.cong (t => Mod.pow i t) (Nat.mulComm (e / f) f)
    _ = Mod.pow (Mod.pow i f) (e / f) := Mod.powMul i f (e / f)
    _ = Mod.pow Mod.one (e / f) := Eq.cong (t => Mod.pow t (e / f)) hf
    _ = Mod.one := Mod.onePow (e / f)
  calc Mod.pow i (e % f)
    _ = Mod.one * Mod.pow i (e % f) := Eq.flipped (Mod.oneMul (Mod.pow i (e % f)))
    _ = Mod.pow i (e / f * f) * Mod.pow i (e % f) := Eq.cong (t => t * Mod.pow i (e % f)) whole.flipped
    _ = Mod.pow i (e / f * f + e % f) := Eq.flipped (Mod.powAdd i (e / f * f) (e % f))
    _ = Mod.pow i e := Eq.cong (t => Mod.pow i t) (Nat.divModEq e f).flipped
    _ = Mod.one := he

--| If `i ^ e` and `i ^ f` are 1, so is `i` to their gcd, in any modulus: by
--| Euclid's algorithm on the exponents ([`Mod.powMod`]). What "the order of `i`
--| divides `e`" would give, without defining the order.
theorem Mod.powGcd ∀ [n: Nat]
    (i: Mod n) (e f: Nat)
    (he: Mod.pow i e = Mod.one)
    (hf: Mod.pow i f = Mod.one):
    Mod.pow i (Nat.gcd e f) = Mod.one
    decreasing f
:=
  match f with
    | Zero => rewrite Nat.gcdZero e then he
    | Succ c =>
      rewrite Nat.gcdStep e c then
        Mod.powGcd i (Succ c) (e % Succ c) hf (Mod.powMod i e (Succ c) he hf) [decreasing := Nat.modLt e (Succ c)]

--| The reciprocal, total: `Mod.inv`'s answer, and 0 for 0 (which has none,
--| in any modulus above 1) and wherever [`Mod.inv`] finds nothing. In a prime
--| modulus this is the `inv` of the field [`Mod.field`].
def Mod.invOrZero [n: Nat] (i: Mod n): Mod n := if i.isZero then Mod.zero else (Mod.inv i).getOrElse Mod.zero

--| 0 is its own [`Mod.invOrZero`], as dividing by 0 gives 0 elsewhere in std.
theorem Mod.invOrZeroZero ∀ [n: Nat]: Mod.invOrZero (Mod.zero: Mod n) = Mod.zero := byComputing

--| A number other than 0 isn't `isZero`.
theorem Mod.isZeroFalse ∀ [n: Nat] (i: Mod n) (nonzero: i ≠ Mod.zero): i.isZero = False :=
  let value: i.value ≠ 0 := Mod.valueNeZero i nonzero
  match i.value with
    | Zero => Void.impossible (value byComputing)
    | Succ _ => byComputing

--| A number other than 0 times its [`Mod.invOrZero`] is 1, in a prime
--| modulus: it isn't `isZero`, so the reciprocal is the one [`Mod.invPrime`]
--| says [`Mod.inv`] finds.
theorem Mod.mulInvOrZero ∀ [p: Nat]
    (prime: Nat.Prime p)
    (i: Mod p)
    (nonzero: i ≠ Mod.zero):
    i * Mod.invOrZero i = Mod.one :=
  let (j, found, inverse) := Mod.invPrime prime i nonzero
  let notZero: i.isZero = False := Mod.isZeroFalse i nonzero
  rewrite notZero, found then inverse

--| `Mod p` is a field when `p` is prime, given the proof: the commutative
--| ring and decidable equality `Mod p` already has, with [`Mod.invOrZero`]
--| as the reciprocal. Generic code over `[auto field: Field k]` gets it by
--| name, `Linear.solve [field := Mod.field prime]`, and
--| `VectorSpace.ofField [field := Mod.field prime]` makes `Mod p` a vector
--| space over itself. A literal modulus's proof is
--| `Nat.primeOfIsPrime 7 byComputing`; a run-time one comes from testing
--| `Nat.isPrime p`.
def Mod.field [p: Nat] (prime: Nat.Prime p): Field (Mod p) := {
  ring = Mod.instCommutativeRing,
  decEq = Mod.instDecEq,
  inv = Mod.invOrZero,
  invZero = Mod.invOrZeroZero,
  mulInv = x nonzero => Mod.mulInvOrZero prime x nonzero,
  zeroNeOne = same => Mod.oneNeZero prime same.flipped
}

--| 7 is prime, the cheapest way: decide it.
theorem Mod.prime7: Nat.Prime 7 := Nat.primeOfIsPrime 7 byComputing

test "Mod.field: 3 * x = 1 in Mod 7 through generic Field code" :=
  let field := Mod.field Mod.prime7
  let x: Mod 7 := Field.inv [field := field] (Mod.ofNat 3) * Mod.one
  x == Mod.ofNat 5 ∧ Mod.ofNat 3 * x == Mod.one

test "Mod.field: 3 * x = 1 in Mod 7 through VectorSpace.ofField" :=
  let field := Mod.field Mod.prime7
  let x: Mod 7 :=
    VectorSpace.scale
      [field := field]
      [vectorSpace := VectorSpace.ofField [field := field]]
      (Field.inv [field := field] (Mod.ofNat 3))
      Mod.one
  x == Mod.ofNat 5 ∧ Mod.ofNat 3 * x == Mod.one
