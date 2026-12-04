--| Choosing the transform's modulus: the first prime `multiple * size + 1` above the largest sum,
--| with a root of unity of order `size`. The search always finishes: there is always such a prime
--| (a case of Dirichlet's theorem on primes in arithmetic progressions, [`primeAhead`]), and for an
--| odd prime the root search always finds a root (`rootFromFinds`).
namespace Aoc.Year2026.Day04.Periodicity
import Aoc.Year2026.Day04.Periodicity.Roots (IsPowerOfTwo, TransformModulus, rootFrom, rootFromFinds)
import Std (Nat, Option)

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
