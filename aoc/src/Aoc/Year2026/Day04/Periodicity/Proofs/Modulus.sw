--| The modulus the search chooses is prime and suits the transform ([`findTransformModulusSuits`]):
--| above the bound, with a root whose `size / 2`th power is -1, and the size invertible.

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (
  IsPowerOfTwo,
  PrimeAhead,
  TransformModulus,
  findTransformModulus,
  primeAhead,
  primeStillAhead,
  rootCandidate,
  rootFrom,
  searchFrom,
  searchLimit
)
import Std (Bool, DecEq, Eq, Mod, Nat, Option)

--| What the root search returns suits, for the modulus it was given.
theorem rootFromSuits ∀ (modulus size bound base: Nat) (chosen: TransformModulus)
    (found: rootFrom modulus size bound base = Some chosen):
    chosen.suits size bound = True ∧ chosen.modulus = modulus
    decreasing modulus - base
:=
  match within: Nat.leq (base + 1) modulus with
    | False =>
      let none: rootFrom modulus size bound base = None := rewrite rootFrom.unfold modulus size bound base, within
      (Option.someNotNone chosen (Eq.trans found.flipped none)).impossible
    | True =>
      match fits: (rootCandidate modulus size base).suits size bound with
        | True =>
          let same: Some (rootCandidate modulus size base) = Some chosen :=
            rewrite rootFrom.unfold modulus size bound base, within, fits at found then found
          let chosenIs := Option.someInjective same
          (rewrite <- chosenIs then fits, rewrite <- chosenIs)
        | False =>
          let onward: rootFrom modulus size bound (base + 1) = Some chosen :=
            rewrite rootFrom.unfold modulus size bound base, within, fits at found then found
          rootFromSuits modulus size bound (base + 1) chosen onward [decreasing := arithmetic]

--| What the search from any multiple returns is prime and suits.
theorem searchFromSuits ∀ (size bound: Nat)
    (powerOfTwo: IsPowerOfTwo size) (multiple: Nat)
    (ahead: PrimeAhead size bound multiple):
    (searchFrom size bound powerOfTwo multiple ahead).suits size bound = True
      ∧ Nat.Prime (searchFrom size bound powerOfTwo multiple ahead).modulus
    decreasing searchLimit size bound - multiple
:=
  let candidate := multiple * size + 1
  match tried: (if Nat.isPrime candidate then rootFrom candidate size bound 2 else None) with
    | Some chosen =>
      let returned := searchFrom.eq.some size bound powerOfTwo multiple ahead chosen tried
      match prime: Nat.isPrime candidate with
        | True =>
          let found: rootFrom candidate size bound 2 = Some chosen := tried
          let (suited, modulusIs) := rootFromSuits candidate size bound 2 chosen found
          rewrite returned then (suited, rewrite modulusIs then (Nat.isPrimeIff candidate).forward prime)
    | None =>
      let (stillAhead, notPast) := primeStillAhead size bound multiple powerOfTwo ahead tried
      rewrite searchFrom.eq.none size bound powerOfTwo multiple ahead tried then
        searchFromSuits size bound powerOfTwo (multiple + 1) stillAhead [decreasing := arithmetic [notPast]]

theorem findTransformModulusSuits ∀ (size bound: Nat)
    (powerOfTwo: IsPowerOfTwo size):
    (findTransformModulus size bound powerOfTwo).suits size bound = True
      ∧ Nat.Prime (findTransformModulus size bound powerOfTwo).modulus :=
  searchFromSuits size bound powerOfTwo (bound / size + 1) (primeAhead size bound powerOfTwo)

--| What `suits` checks, as statements.
theorem suitsReads ∀ (chosen: TransformModulus) (size bound: Nat)
    (suited: chosen.suits size bound = True):
    bound < chosen.modulus
      ∧ HalfTurn chosen.rootMod size
      ∧ (Mod.inv (Mod.ofNat size: Mod chosen.modulus)).isSome = True :=
  let (above, rest) := Bool.andElim _ _ suited
  let (turn, invertible) := Bool.andElim _ _ rest
  let halfTurn: HalfTurn chosen.rootMod size := match one: size == 1 with
    | True => Inl (DecEq.sound one)
    | False => Inr (DecEq.sound (Bool.orOfLeftFalse _ _ turn one))
  (above, halfTurn, invertible)
