--| `rootFrom` finds a root for every odd prime it is given that is one more than a multiple of the
--| size ([`rootFromFinds`]): some `g` has `g ^ ((p - 1) / 2) = -1` (`Mod.existsPowHalfNegOne`), so
--| `g ^ ((p - 1) / size)` is a root of the order wanted, and the search reaches it if it finds
--| nothing sooner.

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (IsPowerOfTwo, TransformModulus, rootFrom)
import Std (Bool, DecEq, Eq, Mod, Nat, Option)

--| The candidate `rootFrom` tries at `base`.
def rootCandidate (modulus size base: Nat): TransformModulus :=
  { modulus, root = (Mod.pow (Mod.ofNat base: Mod modulus) ((modulus - 1) / size)).value }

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

theorem rootFromFinds ∀ (modulus size bound: Nat)
    (prime: Nat.Prime modulus)
    (odd: modulus ≠ 2)
    (powerOfTwo: IsPowerOfTwo size)
    (divides: (modulus - 1) % size = 0)
    (above: bound < modulus):
    rootFrom modulus size bound 2 ≠ None :=
  let (g, low, high, half) := Mod.existsPowHalfNegOne prime odd
  rootFromReaches modulus size bound g 2 high low (rootSuits modulus size bound g prime powerOfTwo divides above half)
