--| Primes one more than a multiple of a power of two, `p = c * 2^k + 1`: the
--| moduli a number-theoretic transform of size `2^k` needs. A number whose
--| power `2^k` is -1 forces its prime modulus into that form
--| ([`Mod.primeOneModPowTwo`]), and there is such a prime above any bound, below
--| an explicit limit ([`Nat.existsPrimeOneModPowTwoBelow`]).

--| -1 isn't 0 in a prime modulus.
theorem Mod.negOneNeZero ∀ [p: Nat] (prime: Nat.Prime p): (-Mod.one: Mod p) ≠ Mod.zero := zero =>
  Mod.oneNeZero prime
    (calc (Mod.one: Mod p)
      _ = -(-Mod.one) := Eq.flipped (Mod.negNeg Mod.one)
      _ = -Mod.zero := Eq.cong Mod.neg zero
      _ = Mod.zero := Mod.negZero)

--| -1 isn't 1 in an odd prime modulus: otherwise `2 = 1 + 1 = 1 + -1 = 0`, so
--| `p` divides 2.
theorem Mod.negOneNeOne ∀ [p: Nat] (prime: Nat.Prime p) (odd: p ≠ 2): (-Mod.one: Mod p) ≠ Mod.one := same =>
  let two: (Mod.ofNat 2: Mod p) = Mod.zero := calc (Mod.ofNat 2: Mod p)
    _ = Mod.ofNat 1 + Mod.ofNat 1 := Mod.ofNatAdd 1 1
    _ = Mod.one + -Mod.one := Eq.cong (t => Mod.one + t) same.flipped
    _ = Mod.zero := Mod.addNeg Mod.one
  let divides: Nat.divides p 2 = True := rewrite <- Mod.sizePrime prime then (Mod.ofNatEqZero 2).forward two
  odd (arithmetic [Nat.dividesLe p 2 byComputing divides, prime.left])

--| -1 to an even power is 1.
theorem Mod.negOnePowEven ∀ [n: Nat] (t: Nat): Mod.pow (-Mod.one: Mod n) (2 * t) = Mod.one :=
  let square: Mod.pow (-Mod.one: Mod n) 2 = Mod.one := calc Mod.pow (-Mod.one: Mod n) 2
    _ = -Mod.one * Mod.pow (-Mod.one: Mod n) 1 := Mod.powSucc (-Mod.one) 1
    _ = -Mod.one * -Mod.one := Eq.cong (s => -Mod.one * s) (Mod.powOne (-Mod.one))
    _ = -(-Mod.one * Mod.one) := Mod.mulNeg (-Mod.one) Mod.one
    _ = -(-Mod.one) := Eq.cong Mod.neg (Mod.mulOne (-Mod.one))
    _ = Mod.one := Mod.negNeg Mod.one
  calc Mod.pow (-Mod.one: Mod n) (2 * t)
    _ = Mod.pow (Mod.pow (-Mod.one) 2) t := Mod.powMul (-Mod.one) 2 t
    _ = Mod.pow Mod.one t := Eq.cong (s => Mod.pow s t) square
    _ = Mod.one := Mod.onePow t

--| -1 to an odd power is -1.
theorem Mod.negOnePowOdd ∀ [n: Nat] (t: Nat): Mod.pow (-Mod.one: Mod n) (2 * t + 1) = -Mod.one :=
  let even: Mod.pow (-Mod.one: Mod n) (2 * t) = Mod.one := Mod.negOnePowEven t
  calc Mod.pow (-Mod.one: Mod n) (2 * t + 1)
    _ = -Mod.one * Mod.pow (-Mod.one) (2 * t) := Mod.powSucc (-Mod.one) (2 * t)
    _ = -Mod.one * Mod.one := Eq.cong (s => -Mod.one * s) even
    _ = -Mod.one := Mod.mulOne (-Mod.one)

--| If `x ^ (2^k)` is -1 in an odd prime modulus `p = c * 2^k + 1`, then `c` is
--| even: by Fermat `x ^ (p - 1) = 1`, and `x ^ (p - 1)` is `(-1) ^ c`, which is
--| -1 for an odd `c`.
theorem Mod.multipleEven ∀ [p: Nat]
    (prime: Nat.Prime p)
    (odd: p ≠ 2)
    (x: Mod p) (k c: Nat)
    (h: Mod.pow x (Nat.pow 2 k) = -Mod.one)
    (split: p = c * Nat.pow 2 k + 1):
    c % 2 = 0 :=
  let below := Nat.pow 2 k - 1
  let positive: Nat.pow 2 k = below + 1 := arithmetic [Nat.powSuccPos 1 k]
  let nonzero: x ≠ Mod.zero := zero =>
    Mod.negOneNeZero prime
      (calc (-Mod.one: Mod p)
        _ = Mod.pow x (Nat.pow 2 k) := h.flipped
        _ = Mod.pow x (below + 1) := Eq.cong (t => Mod.pow x t) positive
        _ = x * Mod.pow x below := Mod.powSucc x below
        _ = Mod.zero * Mod.pow x below := Eq.cong (t => t * Mod.pow x below) zero
        _ = Mod.zero := Mod.zeroMul (Mod.pow x below))
  let exponent: p - 1 = Nat.pow 2 k * c := arithmetic [split, Nat.mulComm c (Nat.pow 2 k)]
  let power: Mod.pow (-Mod.one: Mod p) c = Mod.one := calc Mod.pow (-Mod.one: Mod p) c
    _ = Mod.pow (Mod.pow x (Nat.pow 2 k)) c := Eq.cong (t => Mod.pow t c) h.flipped
    _ = Mod.pow x (Nat.pow 2 k * c) := Eq.flipped (Mod.powMul x (Nat.pow 2 k) c)
    _ = Mod.pow x (p - 1) := Eq.cong (t => Mod.pow x t) exponent.flipped
    _ = Mod.one := Mod.powPrimeSubOne prime x nonzero
  if even: c % 2 = 0 then even
  else
    let halves: c = 2 * (c / 2) + 1 := arithmetic [Nat.divModEq c 2, Nat.modLt c 2, even]
    Void.impossible
      (Mod.negOneNeOne prime odd
        (calc (-Mod.one: Mod p)
          _ = Mod.pow (-Mod.one) (2 * (c / 2) + 1) := Eq.flipped (Mod.negOnePowOdd (c / 2))
          _ = Mod.pow (-Mod.one) c := Eq.cong (t => Mod.pow (-Mod.one: Mod p) t) halves.flipped
          _ = Mod.one := power))

--| One step up: if `x ^ (2^k)` is -1 in an odd prime modulus `p = c * 2^k + 1`,
--| then `p` is also one more than a multiple of `2^(k + 1)`, since `c` is even
--| ([`Mod.multipleEven`]).
theorem Mod.primeOneModPowTwoStep ∀ [p: Nat]
    (prime: Nat.Prime p)
    (odd: p ≠ 2)
    (x: Mod p) (k c: Nat)
    (h: Mod.pow x (Nat.pow 2 k) = -Mod.one)
    (split: p = c * Nat.pow 2 k + 1):
    ∃ (d: Nat) => p = d * Nat.pow 2 (k + 1) + 1 :=
  let half: c = c / 2 * 2 := arithmetic [Nat.divModEq c 2, Mod.multipleEven prime odd x k c h split]
  (c / 2, algebra [split, Nat.pow 2 k * half])

--| A number whose power `2^k` is -1, in an odd prime modulus `p`, makes `p` one
--| more than a multiple of `2^(k + 1)` (Mathlib's `orderOf_eq_prime_pow` with
--| `ZMod.orderOf_dvd_card_sub_one`). By induction on `k`, from `x * x`, whose
--| power `2^(k - 1)` is -1: `p - 1` is a multiple of `2^k`, and
--| [`Mod.primeOneModPowTwoStep`] doubles that.
theorem Mod.primeOneModPowTwo ∀ [p: Nat]
    (prime: Nat.Prime p)
    (odd: p ≠ 2)
    (x: Mod p) (k: Nat)
    (h: Mod.pow x (Nat.pow 2 k) = -Mod.one):
    ∃ (c: Nat) => p = c * Nat.pow 2 (k + 1) + 1 :=
  match k with
    | Zero => Mod.primeOneModPowTwoStep prime odd x 0 (p - 1) h (arithmetic [prime.left])
    | Succ j =>
      let square2: x * x = Mod.pow x 2 := calc x * x
        _ = x * Mod.pow x 1 := Eq.cong (t => x * t) (Mod.powOne x).flipped
        _ = Mod.pow x 2 := Eq.flipped (Mod.powSucc x 1)
      let square: Mod.pow (x * x) (Nat.pow 2 j) = -Mod.one := calc Mod.pow (x * x) (Nat.pow 2 j)
        _ = Mod.pow (Mod.pow x 2) (Nat.pow 2 j) := Eq.cong (t => Mod.pow t (Nat.pow 2 j)) square2
        _ = Mod.pow x (2 * Nat.pow 2 j) := Eq.flipped (Mod.powMul x 2 (Nat.pow 2 j))
        _ = Mod.pow x (Nat.pow 2 j * 2) := Eq.cong (t => Mod.pow x t) (Nat.mulComm 2 (Nat.pow 2 j))
        _ = -Mod.one := h
      let (c, split) := Mod.primeOneModPowTwo prime odd (x * x) j square
      Mod.primeOneModPowTwoStep prime odd x (Succ j) c h split

--| An upper limit for the prime of [`Nat.existsPrimeOneModPowTwoBelow`]. Far too big to compute:
--| it is there so that a search for the prime has a `decreasing` measure.
def Nat.primeOneModPowTwoLimit (k bound: Nat): Nat := Nat.pow (Nat.factorial (bound + 2)) (Nat.pow 2 k) + 1

test "Nat.primeOneModPowTwoLimit" := Nat.primeOneModPowTwoLimit 1 0 == 5 ∧ Nat.primeOneModPowTwoLimit 0 1 == 7

--| A prime factor `q` of `x ^ e + 1`, for `x = (bound + 2)!` and `e` at least 1,
--| is above `bound + 2`, and `x ^ e` is -1 modulo `q`.
theorem Nat.primeFactorPowFactorialSucc ∀ (bound e q: Nat)
    (positive: 1 ≤ e)
    (prime: Nat.Prime q)
    (divides: Nat.divides q (Nat.pow (Nat.factorial (bound + 2)) e + 1) = True):
    bound + 2 < q ∧ Mod.pow (Mod.ofNat (Nat.factorial (bound + 2)): Mod q) e = -Mod.one :=
  let x := Nat.factorial (bound + 2)
  let zero: (Mod.ofNat (Nat.pow x e + 1): Mod q) = Mod.zero :=
    (Mod.ofNatEqZero (Nat.pow x e + 1)).backward (rewrite Mod.sizePrime prime then divides)
  let negOne: Mod.pow (Mod.ofNat x: Mod q) e = -Mod.one :=
    Mod.eqNegOfAddEqZero
      (Mod.pow (Mod.ofNat x) e)
      Mod.one
      (calc Mod.pow (Mod.ofNat x: Mod q) e + Mod.one
        _ = Mod.ofNat (Nat.pow x e) + Mod.ofNat 1 := Eq.cong (t => t + Mod.one) (Mod.ofNatPow x e).flipped
        _ = Mod.ofNat (Nat.pow x e + 1) := Eq.flipped (Mod.ofNatAdd (Nat.pow x e) 1)
        _ = Mod.zero := zero)
  if small: q ≤ bound + 2 then
    let factor: (Mod.ofNat x: Mod q) = Mod.zero :=
      (Mod.ofNatEqZero x).backward
        (rewrite Mod.sizePrime prime then Nat.dividesFactorial q (bound + 2) (arithmetic [prime.left]) small)
    let below := e - 1
    Void.impossible
      (Mod.negOneNeZero prime
        (calc (-Mod.one: Mod q)
          _ = Mod.pow (Mod.ofNat x) e := negOne.flipped
          _ = Mod.pow (Mod.ofNat x) (below + 1) := Eq.cong (t => Mod.pow (Mod.ofNat x: Mod q) t) (arithmetic [positive])
          _ = Mod.ofNat x * Mod.pow (Mod.ofNat x) below := Mod.powSucc (Mod.ofNat x) below
          _ = Mod.zero * Mod.pow (Mod.ofNat x) below := Eq.cong (t => t * Mod.pow (Mod.ofNat x) below) factor
          _ = Mod.zero := Mod.zeroMul (Mod.pow (Mod.ofNat x) below)))
  else (arithmetic [small], negOne)

--| For every `k` and `bound` there is a prime `p = c * 2^k + 1` above
--| `bound + 2` and at most [`Nat.primeOneModPowTwoLimit`] (Mathlib's
--| `Nat.exists_prime_gt_modEq_one`, for powers of two and with a limit). For
--| `k = j + 1`, a prime factor of `x ^ (2^j) + 1`, with `x = (bound + 2)!`, is
--| above `bound + 2` and has `x ^ (2^j) = -1` modulo it
--| ([`Nat.primeFactorPowFactorialSucc`]), so [`Mod.primeOneModPowTwo`] puts it
--| in the form; for `k = 0` any prime factor of `x + 1` does.
theorem Nat.existsPrimeOneModPowTwoBelow ∀ (k bound: Nat):
    ∃ (p: Nat) => ∃ (c: Nat) => Nat.Prime p
      ∧ bound + 2 < p
      ∧ p = c * Nat.pow 2 k + 1
      ∧ p ≤ Nat.primeOneModPowTwoLimit k bound :=
  let x := Nat.factorial (bound + 2)
  let positive: 1 ≤ x := Nat.factorialPositive (bound + 2)
  match k with
    | Zero =>
      let (q, prime, divides) := Nat.existsPrimeFactor (Nat.pow x 1 + 1) (arithmetic [Nat.powPos x 1 positive])
      let (above, _) := Nat.primeFactorPowFactorialSucc bound 1 q byComputing prime divides
      (q, q - 1, prime, above, arithmetic [above], Nat.dividesLe q (Nat.pow x 1 + 1) (arithmetic) divides)
    | Succ j =>
      let e := Nat.pow 2 j
      let (q, prime, divides) := Nat.existsPrimeFactor (Nat.pow x e + 1) (arithmetic [Nat.powPos x e positive])
      let (above, negOne) := Nat.primeFactorPowFactorialSucc bound e q (Nat.powSuccPos 1 j) prime divides
      let (c, split) := Mod.primeOneModPowTwo prime (arithmetic [above]) (Mod.ofNat x) j negOne
      let grow: Nat.pow x e ≤ Nat.pow x (Nat.pow 2 (Succ j)) :=
        Nat.powLePowRight x e (Nat.pow 2 (Succ j)) positive (Nat.powMono 1 j (Succ j) (arithmetic))
      (q, c, prime, above, split, arithmetic [Nat.dividesLe q (Nat.pow x e + 1) (arithmetic) divides, grow])

--| For every `k` and `bound` there is a prime `p = c * 2^k + 1` above `bound + 2`
--| (Mathlib's `Nat.exists_prime_gt_modEq_one`, for powers of two).
theorem Nat.existsPrimeOneModPowTwo ∀ (k bound: Nat):
    ∃ (p: Nat) => ∃ (c: Nat) => Nat.Prime p ∧ bound + 2 < p ∧ p = c * Nat.pow 2 k + 1 :=
  let (p, c, prime, above, split, _) := Nat.existsPrimeOneModPowTwoBelow k bound
  (p, c, prime, above, split)
