--| Prime numbers: `Nat.Prime` as a proposition, `Nat.isPrime` as the test
--| that decides it, and the first facts about primes: every number from 2 up has
--| a prime factor, there are primes above any bound, and Euclid's lemma.

--| Whether some `k + 2` with `(k + 2) ^ 2 ≤ n` divides `n`, trying `d + 2`,
--| `d + 3`, ... in turn.
def Nat.hasSmallDivisor (n d: Nat): Bool
    decreasing n - d
:=
  if h: Nat.leq ((d + 2) * (d + 2)) n = True then
    if n % (d + 2) == 0 then True
    else Nat.hasSmallDivisor n (d + 1) [decreasing := arithmetic [Nat.leMulRight (d + 2) (d + 2) (d + 2) arithmetic]]
  else False

--| Whether `n` is prime: at least 2, and with no divisor from 2 up to its
--| square root, by trial division (one step per candidate, so about `√n` steps).
--| `Nat.isPrime 0`, `Nat.isPrime 1` and `Nat.isPrime 4` are `False`; 2, 3, 5 and 998244353 are `True`.
def Nat.isPrime (n: Nat): Bool := Nat.leq 2 n && !(Nat.hasSmallDivisor n 0)

test "Nat.isPrime" :=
  Nat.isPrime 2
    ∧ Nat.isPrime 3
    ∧ Nat.isPrime 5
    ∧ Nat.isPrime 97
    ∧ Nat.isPrime 998244353
    ∧ !(Nat.isPrime 0)
    ∧ !(Nat.isPrime 1)
    ∧ !(Nat.isPrime 4)
    ∧ !(Nat.isPrime 9)
    ∧ !(Nat.isPrime 25)
    ∧ !(Nat.isPrime 998244351)

--| `p` is prime: at least 2, and divisible only by 1 and itself.
def Nat.Prime (p: Nat): Prop := 2 ≤ p ∧ ∀ (d: Nat) => Nat.divides d p → d = 1 ∨ d = p

theorem Nat.hasSmallDivisorFalse ∀ (n d: Nat)
    (outside: Nat.leq ((d + 2) * (d + 2)) n = False):
    Nat.hasSmallDivisor n d = False :=
  rewrite Nat.hasSmallDivisor.unfold n d, outside

theorem Nat.hasSmallDivisorHit ∀ (n d: Nat)
    (within: Nat.leq ((d + 2) * (d + 2)) n = True)
    (hit: (n % (d + 2) == 0) = True):
    Nat.hasSmallDivisor n d = True :=
  rewrite Nat.hasSmallDivisor.unfold n d, within, hit

theorem Nat.hasSmallDivisorMiss ∀ (n d: Nat)
    (within: Nat.leq ((d + 2) * (d + 2)) n = True)
    (miss: (n % (d + 2) == 0) = False):
    Nat.hasSmallDivisor n d = Nat.hasSmallDivisor n (d + 1) :=
  rewrite Nat.hasSmallDivisor.unfold n d, within, miss

theorem Nat.hasSmallDivisorSound ∀ (n d: Nat)
    (found: Nat.hasSmallDivisor n d = True):
    ∃ (j: Nat) => d + 2 ≤ j ∧ j * j ≤ n ∧ Nat.divides j n = True
    decreasing n - d
:=
  match within: Nat.leq ((d + 2) * (d + 2)) n with
    | False => Void.impossible (Bool.falseNotTrue (Eq.trans (Nat.hasSmallDivisorFalse n d within).flipped found))
    | True =>
      match hit: (n % (d + 2) == 0) with
        | True => (d + 2, Nat.leRefl (d + 2), within.read, Eq.trans (Nat.dividesMod (d + 2) n) hit)
        | False =>
          let (j, above, square, divides) :=
            Nat.hasSmallDivisorSound n
              (d + 1)
              (Eq.trans (Nat.hasSmallDivisorMiss n d within hit).flipped found)
              [decreasing := arithmetic [Nat.leMulRight (d + 2) (d + 2) (d + 2) arithmetic, within.read]]
          (j, arithmetic [above], square, divides)

--| A square at least `(d + 2)²` within `n`, from `j ≥ d + 2` with `j * j ≤ n`.
theorem Nat.squareAbove ∀ (d j n: Nat) (above: d + 2 ≤ j) (square: j * j ≤ n): (d + 2) * (d + 2) ≤ n :=
  arithmetic [Nat.leMulRight (d + 2) j (d + 2) above, Nat.leMulRight (d + 2) j j above, Nat.mulComm j (d + 2)]

theorem Nat.hasSmallDivisorComplete ∀ (n d j: Nat)
    (above: d + 2 ≤ j)
    (square: j * j ≤ n)
    (divides: Nat.divides j n = True):
    Nat.hasSmallDivisor n d = True
    decreasing n - d
:=
  match within: Nat.leq ((d + 2) * (d + 2)) n with
    | False =>
      Void.impossible (arithmetic [Nat.leqFalse ((d + 2) * (d + 2)) n within, Nat.squareAbove d j n above square])
    | True =>
      match hit: (n % (d + 2) == 0) with
        | True => Nat.hasSmallDivisorHit n d within hit
        | False =>
          let different: d + 2 ≠ j := same =>
            let dividesAtD: Nat.divides (d + 2) n = True := J (y q => Nat.divides y n = True) divides same.flipped
            Bool.falseNotTrue (Eq.trans hit.flipped (Eq.trans (Nat.dividesMod (d + 2) n).flipped dividesAtD))
          rewrite Nat.hasSmallDivisorMiss n d within hit then
            Nat.hasSmallDivisorComplete n
              (d + 1)
              j
              (arithmetic [different])
              square
              divides
              [decreasing := arithmetic [
                Nat.leMulRight (d + 2) (d + 2) (d + 2) arithmetic,
                Nat.squareAbove d j n above square
              ]]

theorem Nat.primeExample: Nat.Prime 97 := Nat.primeOfIsPrime 97 byComputing

theorem Nat.notPrimeExample: ¬(Nat.Prime 91) := prime =>
  Bool.falseNotTrue (Eq.trans (byComputing: Nat.isPrime 91 = False).flipped (Nat.isPrimeOfPrime 91 prime))

--| A factorisation `n = t * d` with both factors at least 2 shows
--| `Nat.hasSmallDivisor` finding a divisor: the smaller factor.
theorem Nat.hasSmallDivisorOfFactors ∀ (n d t: Nat)
    (e: n = t * d)
    (dBig: 2 ≤ d)
    (tBig: 2 ≤ t):
    Nat.hasSmallDivisor n 0 = True :=
  if order: d ≤ t then
    Nat.hasSmallDivisorComplete n 0 d dBig (arithmetic [Nat.leMulRight d t d order]) (rewrite e then Nat.dividesMul d t)
  else
    Nat.hasSmallDivisorComplete n 0 t tBig
      (arithmetic [Nat.leMulRight t d t (arithmetic [order]), Nat.mulComm d t, e])
      (rewrite e, Nat.mulComm t d then Nat.dividesMul t d)

theorem Nat.primeOfIsPrime ∀ (n: Nat) (decided: Nat.isPrime n = True): Nat.Prime n :=
  let two := Bool.andLeft decided
  let notSmall := Bool.andRight decided
  let none: Nat.hasSmallDivisor n 0 = False := Bool.notTrue (Nat.hasSmallDivisor n 0) notSmall
  Both two.read (d divides =>
    let (t, e) := Iff.forward (Nat.dividesIff d n) divides
    match d with
      | Zero => Void.impossible (arithmetic [e, two.read])
      | Succ Zero => Inl byComputing
      | Succ (Succ k) =>
        match t with
          | Zero => Void.impossible (arithmetic [e, two.read])
          | Succ Zero => Inr (arithmetic [e])
          | Succ (Succ m) =>
            Void.impossible
              (Bool.falseNotTrue
                (Eq.trans none.flipped
                  (Nat.hasSmallDivisorOfFactors n (Succ (Succ k)) (Succ (Succ m)) e arithmetic arithmetic))))

theorem Nat.isPrimeOfPrime ∀ (n: Nat) (prime: Nat.Prime n): Nat.isPrime n = True := match isTwo: Nat.leq 2 n with
  | False => Void.impossible (arithmetic [Nat.leqFalse 2 n isTwo, prime.left])
  | True =>
    match c: Nat.hasSmallDivisor n 0 with
      | True =>
        let (j, above, square, divides) := Nat.hasSmallDivisorSound n 0 c
        match prime.right j divides with
          | Inl one => Void.impossible (arithmetic [one, above])
          | Inr same => Void.impossible (arithmetic [same, square, Nat.leMulRight 2 j j above, prime.left])
      | False => byComputing

@[reading]
theorem Nat.isPrimeIff ∀ (n: Nat): Nat.isPrime n = True ↔ Nat.Prime n :=
  { forward = Nat.primeOfIsPrime n, backward = Nat.isPrimeOfPrime n }

--| A prime other than 2 is odd (Mathlib's `Nat.Prime.odd_of_ne_two`):
--| it leaves 1 on division by 2, since 2 divides it only if it is 2.
theorem Nat.primeOdd ∀ [p: Nat] (prime: Nat.Prime p) (odd: p ≠ 2): p % 2 = 1 :=
  let notEven: p % 2 ≠ 0 := even =>
    let divides: Nat.divides 2 p = True := rewrite Nat.dividesMod 2 p, even
    match prime.right 2 divides with
      | Inl one => arithmetic [one]
      | Inr two => odd two.flipped
  arithmetic [Nat.modLess p 2 (Nat.succNotZero 1), notEven]

--| For an odd prime `p`, `(p - 1) / 2` is exactly half of `p - 1`: adding it to
--| itself gives `p - 1` back, with nothing lost to the division. Euler's
--| criterion and square roots modulo `p` split the exponent `p - 1` this way.
theorem Nat.primeHalfDouble ∀ [p: Nat] (prime: Nat.Prime p) (odd: p ≠ 2): (p - 1) / 2 + (p - 1) / 2 = p - 1 :=
  arithmetic [prime.left, Nat.primeOdd prime odd]

--| Divisibility is transitive (Lean's `Nat.dvd_trans`).
theorem Nat.dividesTrans ∀ (d a b: Nat)
    (da: Nat.divides d a = True)
    (ab: Nat.divides a b = True):
    Nat.divides d b = True :=
  match Iff.forward (Nat.dividesIff d a) da, Iff.forward (Nat.dividesIff a b) ab with
    | Witness s es, Witness t et => Iff.backward (Nat.dividesIff d b) (Witness (t * s) (algebra [et, t * es]))

--| No number from 2 up divides both `a` and `a + 1`.
theorem Nat.notDividesBothSucc ∀ (p a: Nat)
    (two: 2 ≤ p)
    (pa: Nat.divides p a = True)
    (pNext: Nat.divides p (a + 1) = True):
    Void :=
  let (s, es) := Iff.forward (Nat.dividesIff p a) pa
  let remainder: (a + 1) % p = 0 := (Eq.trans (Nat.dividesMod p (a + 1)).flipped pNext).read
  let oneBelow: 1 % p = 1 := Nat.modSmall 1 p two
  let shifted: (1 + s * p) % p = 1 % p := Nat.modAddMul 1 s p
  let same: a + 1 = 1 + s * p := arithmetic [es]
  Void.impossible (arithmetic [rewrite same at remainder, rewrite shifted at (rewrite same at remainder), oneBelow])

theorem Nat.existsPrimeFactor ∀ (n: Nat) (big: 2 ≤ n): ∃ (p: Nat) => Nat.Prime p ∧ Nat.divides p n = True
    decreasing n
:=
  match c: Nat.hasSmallDivisor n 0 with
    | False => (n, Nat.primeOfIsPrime n (rewrite (big: Nat.leq 2 n = True)), Nat.dividesSelf n)
    | True =>
      let (j, above, square, divides) := Nat.hasSmallDivisorSound n 0 c
      let (p, prime, pj) := Nat.existsPrimeFactor j (arithmetic) [decreasing := arithmetic [Nat.leMulRight 2 j j above]]
      (p, prime, Nat.dividesTrans p j n pj divides)

theorem Nat.existsPrimeAbove ∀ (bound: Nat): ∃ (p: Nat) => Nat.Prime p ∧ bound < p :=
  let (p, prime, divides) := Nat.existsPrimeFactor (Nat.factorial bound + 1) (arithmetic [Nat.factorialPositive bound])
  if small: p ≤ bound then
    Void.impossible
      (Nat.notDividesBothSucc p
        (Nat.factorial bound)
        prime.left
        (Nat.dividesFactorial p bound (arithmetic [prime.left]) small)
        divides)
  else (p, prime, arithmetic [small])

theorem Nat.gcdPrime ∀ (p a: Nat) (prime: Nat.Prime p) (h: Nat.divides p a = False): Nat.gcd a p = 1 :=
  let Both (x, ex) (y, ey) := Nat.gcdDivides a p
  match prime.right (Nat.gcd a p) (Iff.backward (Nat.dividesIff (Nat.gcd a p) p) (y, ey)) with
    | Inl one => one
    | Inr same =>
      Void.impossible
        (Bool.falseNotTrue (Eq.trans h.flipped (Iff.backward (Nat.dividesIff p a) (x, Eq.trans ex (rewrite same)))))

--| Euclid's lemma: a prime dividing a product divides a factor (Mathlib's
--| `Nat.Prime.dvd_mul`). From Bézout's identity for `a` and `p` when `p` doesn't
--| divide `a`: `b = (s * a + t * p) * b` is a multiple of `p` in `Int`, and the
--| absolute value of its factor is the `Nat` factor.
theorem Nat.primeDividesMul ∀ (p a b: Nat)
    (prime: Nat.Prime p)
    (h: Nat.divides p (a * b) = True):
    Nat.divides p a = True ∨ Nat.divides p b = True :=
  match c: Nat.divides p a with
    | True => Inl c
    | False =>
      let coprime := Nat.gcdPrime p a prime c
      let (s, t, bezout) := Nat.gcdBezout a p
      let (u, eu) := Iff.forward (Nat.dividesIff p (a * b)) h
      let eu': (a * b).toInt = u.toInt * p.toInt := Eq.cong Nat.toInt eu
      let one: s * a.toInt + t * p.toInt = 1 := rewrite coprime at bezout
      let asInt: b.toInt = (s * u.toInt + t * b.toInt) * p.toInt := algebra [b.toInt * one, s * eu']
      let sizes := Eq.cong Int.natAbs asInt
      Inr
        (Iff.backward (Nat.dividesIff p b) (
          Int.natAbs (s * u.toInt + t * b.toInt),
          Eq.trans
            (Int.natAbsToInt b).flipped
            (Eq.trans sizes (Eq.trans (Int.natAbsMul (s * u.toInt + t * b.toInt) p.toInt) (rewrite Int.natAbsToInt p)))
        ))
