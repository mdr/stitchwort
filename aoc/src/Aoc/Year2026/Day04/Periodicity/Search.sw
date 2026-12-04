--| Choosing the transform's modulus: the first prime `multiple * size + 1` above the largest sum,
--| with a root of unity of order `size`. The search always finishes: there is always such a prime
--| (a case of Dirichlet's theorem on primes in arithmetic progressions, [`primeAhead`]), and for an
--| odd prime the root search always finds a root ([`rootFromFinds`]).
namespace Aoc.Year2026.Day04.Periodicity
import Std (Bool, DecEq, Eq, Mod, Nat, Option)

--| A modulus with a root of unity for transforms of some size.
type TransformModulus = { modulus: Nat, root: Nat }

def TransformModulus.rootMod (chosen: TransformModulus): Mod chosen.modulus := Mod.ofNat chosen.root

--| Whether transforms of `size` points, a power of two, are exact and invertible modulo
--| `chosen.modulus` for results below `bound`. `root ^ (size / 2) = -1` is all the transform
--| needs, in any modulus: the sum of `root ^ (j * k)` over `j` is then zero for every `k` that
--| isn't a multiple of `size`, which is what lets the inverse transform undo it.
def TransformModulus.suits (chosen: TransformModulus) (size bound: Nat): Bool :=
  let root := chosen.rootMod
  bound < chosen.modulus
    && (size == 1 || Mod.pow root (size / 2) == Mod.neg Mod.one)
    && (Mod.inv (Mod.ofNat size: Mod chosen.modulus)).isSome

def IsPowerOfTwo (n: Nat): Prop := ∃ (k: Nat) => n = Nat.pow 2 k

theorem nextPowerOfTwoIs ∀ (n: Nat): IsPowerOfTwo (Nat.nextPowerOfTwo n) := (Nat.ceilLog2 n, byComputing)

--| The candidate `rootFrom` tries at `base`.
def rootCandidate (modulus size base: Nat): TransformModulus :=
  { modulus, root = (Mod.pow (Mod.ofNat base: Mod modulus) ((modulus - 1) / size)).value }

--| The first candidate from `base` up to `modulus` that suits. For an odd prime modulus that is
--| `1` more than a multiple of `size`, it is found by the first `g` that isn't a square modulo it.
def rootFrom (modulus size bound base: Nat): Option TransformModulus
    decreasing modulus - base
:=
  if below: Nat.leq (base + 1) modulus = True then
    let candidate := rootCandidate modulus size base
    if candidate.suits size bound then Some candidate
    else rootFrom modulus size bound (base + 1) [decreasing := arithmetic]
  else None

theorem rootFromFound ∀ (modulus size bound base: Nat)
    (within: Nat.leq (base + 1) modulus = True)
    (suited: (rootCandidate modulus size base).suits size bound = True):
    rootFrom modulus size bound base = Some (rootCandidate modulus size base) :=
  rewrite rootFrom.unfold modulus size bound base, within, suited

theorem rootFromMissed ∀ (modulus size bound base: Nat)
    (within: Nat.leq (base + 1) modulus = True)
    (missed: (rootCandidate modulus size base).suits size bound = False):
    rootFrom modulus size bound base = rootFrom modulus size bound (base + 1) :=
  rewrite rootFrom.unfold modulus size bound base, within, missed

--| Started at or before a `g` whose candidate suits, the search finds something.
theorem rootFromReaches ∀ (modulus size bound g base: Nat)
    (inside: g < modulus)
    (early: base ≤ g)
    (suited: (rootCandidate modulus size g).suits size bound = True):
    rootFrom modulus size bound base ≠ None
    decreasing g - base
:=
  let within: Nat.leq (base + 1) modulus = True := arithmetic
  match fits: (rootCandidate modulus size base).suits size bound with
    | True => rewrite rootFromFound modulus size bound base within fits then (none => cases)
    | False =>
      if same: base = g then
        let clash: False = True := rewrite <- same at suited then rewrite fits at suited then suited
        cases
      else
        rewrite rootFromMissed modulus size bound base within fits then
          rootFromReaches modulus size bound g (base + 1) inside arithmetic suited [decreasing := arithmetic]

--| A power of two is 1 or even.
theorem powerOfTwoOneOrEven ∀ (size: Nat) (powerOfTwo: IsPowerOfTwo size): size = 1 ∨ size = 2 * (size / 2) :=
  let (k, is) := powerOfTwo
  match k with
    | Zero => Inl is
    | Succ j =>
      let doubled: size = 2 * Nat.pow 2 j := rewrite is then Nat.powSucc 2 j
      let halved: size / 2 = Nat.pow 2 j := Nat.divUnique size 2 (Nat.pow 2 j) 0 arithmetic arithmetic
      Inr arithmetic

--| The candidate at a `g` with `g ^ ((p - 1) / 2) = -1` suits: its `size / 2`th power is that.
theorem rootSuits ∀ (modulus size bound g: Nat)
    (prime: Nat.Prime modulus)
    (powerOfTwo: IsPowerOfTwo size)
    (divides: (modulus - 1) % size = 0)
    (above: bound < modulus)
    (half: Mod.pow (Mod.ofNat g: Mod modulus) ((modulus - 1) / 2) = -Mod.one):
    (rootCandidate modulus size g).suits size bound = True :=
  let power: Mod modulus := Mod.pow (Mod.ofNat g) ((modulus - 1) / size)
  let rooted: (rootCandidate modulus size g).rootMod = power := Mod.ofNatValue power
  let (k, sizeIs) := powerOfTwo
  let sizePositive: 0 < size := rewrite sizeIs then Nat.powSuccPos 1 k
  let (two, _) := prime
  let sizeDivides: Nat.divides size (modulus - 1) = True := rewrite Nat.dividesMod size (modulus - 1), divides
  let sizeBelow: size < modulus :=
    let atMost := Nat.dividesLe size (modulus - 1) arithmetic sizeDivides
    arithmetic
  let order: (size == 1 || Mod.pow (rootCandidate modulus size g).rootMod (size / 2) == Mod.neg Mod.one) = True :=
    match powerOfTwoOneOrEven size powerOfTwo with
      | Inl one => rewrite one
      | Inr even =>
        let quotient := (modulus - 1) / size
        let whole: modulus - 1 = quotient * size := arithmetic [Nat.divModEq (modulus - 1) size]
        let split: modulus - 1 = quotient * (size / 2) * 2 + 0 := calc modulus - 1
          _ = quotient * size := whole
          _ = quotient * (2 * (size / 2)) := Eq.cong (s => quotient * s) even
          _ = quotient * (size / 2) * 2 + 0 := algebra
        let exponent: quotient * (size / 2) = (modulus - 1) / 2 :=
          (Nat.divUnique (modulus - 1) 2 (quotient * (size / 2)) 0 arithmetic split).flipped
        let halfPower: Mod.pow power (size / 2) = Mod.neg Mod.one := calc Mod.pow power (size / 2)
          _ = Mod.pow (Mod.ofNat g) (quotient * (size / 2)) := (Mod.powMul (Mod.ofNat g) quotient (size / 2)).flipped
          _ = Mod.pow (Mod.ofNat g) ((modulus - 1) / 2) := rewrite exponent
          _ = Mod.neg Mod.one := half
        Bool.orRight (rewrite rooted, halfPower then DecEq.refl (Mod.neg Mod.one))
  let nonzero: (Mod.ofNat size: Mod modulus) ≠ Mod.zero := zero =>
    let values: (Mod.ofNat size: Mod modulus).value = 0 := Eq.cong ((i: Mod modulus) => i.value) zero
    let wrapped: (Mod.ofNat size: Mod modulus).value = size :=
      rewrite Mod.valueOfNat size, Mod.sizePrime prime then Nat.modSmall size modulus sizeBelow
    arithmetic
  let (inverse, found, _) := Mod.invPrime prime (Mod.ofNat size) nonzero
  let invertible: (Mod.inv (Mod.ofNat size: Mod modulus)).isSome = True := rewrite found
  Bool.andIntro above (Bool.andIntro order invertible)

--| For an odd prime one more than a multiple of the size, the root search finds a root.
theorem rootFromFinds ∀ (modulus size bound: Nat)
    (prime: Nat.Prime modulus)
    (odd: modulus ≠ 2)
    (powerOfTwo: IsPowerOfTwo size)
    (divides: (modulus - 1) % size = 0)
    (above: bound < modulus):
    rootFrom modulus size bound 2 ≠ None :=
  let (g, low, high, half) := Mod.existsPowHalfNegOne prime odd
  rootFromReaches modulus size bound g 2 high low (rootSuits modulus size bound g prime powerOfTwo divides above half)

--| A modulus for transforms of `size` points whose results are below `bound`. One exists only
--| when `size` is a power of two: for an odd size the root would have to be -1 and of odd order.
def findTransformModulus (size bound: Nat) (powerOfTwo: IsPowerOfTwo size): TransformModulus :=
  searchFrom size bound powerOfTwo (bound / size + 1) (primeAhead size bound powerOfTwo)

def searchFrom (size bound: Nat)
    (powerOfTwo: IsPowerOfTwo size) (multiple: Nat)
    (ahead: PrimeAhead size bound multiple):
    TransformModulus
    decreasing searchLimit size bound - multiple
:=
  let candidate := multiple * size + 1
  match tried: (if Nat.isPrime candidate then rootFrom candidate size bound 2 else None) with
    | Some chosen => chosen
    | None =>
      let (stillAhead, notPast) := primeStillAhead size bound multiple powerOfTwo ahead tried
      searchFrom size bound powerOfTwo (multiple + 1) stillAhead [decreasing := arithmetic [notPast]]

--| How far the search can go: a prime `multiple * size + 1` above `bound` is certain to turn up
--| before this multiple. The number is far too large to reach; it only shows the search ends.
def searchLimit (size bound: Nat): Nat := Nat.pow (Nat.factorial (bound + 2)) size + 1

--| Some multiple from `multiple` up to the search's limit gives an odd prime above `bound`.
def PrimeAhead (size bound multiple: Nat): Prop :=
  ∃ (good: Nat) => multiple ≤ good
    ∧ good ≤ searchLimit size bound
    ∧ Nat.Prime (good * size + 1)
    ∧ good * size + 1 ≠ 2
    ∧ bound < good * size + 1

--| There is an odd prime `multiple * size + 1` above `bound`, for `size` a power of two
--| (`Nat.existsPrimeOneModPowTwoBelow`).
theorem primeAhead ∀ (size bound: Nat) (powerOfTwo: IsPowerOfTwo size): PrimeAhead size bound (bound / size + 1) :=
  let (k, sizeIs) := powerOfTwo
  let (p, c, prime, above, pIs, belowLimit) := Nat.existsPrimeOneModPowTwoBelow k bound
  let primeIs: c * size + 1 = p := rewrite sizeIs then pIs.flipped
  let sizePositive: 0 < size := rewrite sizeIs then Nat.powSuccPos 1 k
  let early: bound / size < c := Nat.divLtOfLtMul bound size c (arithmetic [Nat.mulComm c size])
  let grows: c ≤ c * size := Nat.leMulPos c size sizePositive
  let limit: p ≤ searchLimit size bound := rewrite sizeIs then belowLimit
  (c, arithmetic, arithmetic, rewrite primeIs then prime, arithmetic, arithmetic)

--| A multiple the search passes over isn't the prime ahead, so the prime is still ahead, and the
--| multiple is short of the limit.
theorem primeStillAhead ∀ (size bound multiple: Nat)
    (powerOfTwo: IsPowerOfTwo size)
    (ahead: PrimeAhead size bound multiple)
    (missed: (if Nat.isPrime (multiple * size + 1) then rootFrom (multiple * size + 1) size bound 2 else None) = None):
    PrimeAhead size bound (multiple + 1) ∧ multiple < searchLimit size bound :=
  let (good, early, late, prime, odd, above) := ahead
  if same: good = multiple then
    let candidate := multiple * size + 1
    let (k, sizeIs) := powerOfTwo
    let sizePositive: 0 < size := rewrite sizeIs then Nat.powSuccPos 1 k
    let divides: (candidate - 1) % size = 0 :=
      let back: candidate - 1 = 0 + multiple * size := arithmetic
      rewrite back, Nat.modAddMul 0 multiple size then Nat.modSmall 0 size sizePositive
    let isPrime: Nat.isPrime candidate = True := (Nat.isPrimeIff candidate).backward (rewrite <- same then prime)
    let none: rootFrom candidate size bound 2 = None := rewrite isPrime at missed then missed
    let finds :=
      rootFromFinds candidate size bound
        (rewrite <- same then prime)
        (rewrite <- same then odd)
        powerOfTwo
        divides
        (rewrite <- same then above)
    (finds none).impossible
  else ((good, arithmetic, late, prime, odd, above), arithmetic)
