--| What `mismatches` computes, for any prime modulus with a suitable root: the transforms of the
--| codes' powers, combined at each root ([`spectrum`]), are the transform of the combined
--| correlations ([`spectrumIsDft`]), so transforming back gives every shift's mismatch count
--| ([`spectrumCounts`]).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (IsPowerOfTwo, atRoots, inverseTransform, mirrored)
import Std (Array, Eq, List, Mod, Nat)

theorem tabulateSize ∀ (count: Nat) (f: Nat → a): (Array.tabulate count f).size = count :=
  rewrite List.lengthMap (0 ..< count) f then List.lengthRange 0 count

theorem tabulateGetOr ∀ (count: Nat) (f: Nat → a) (index: Nat) (fallback: a)
    (below: index < count):
    (Array.tabulate count f).getOr index fallback = f index :=
  rewrite List.getOrMapRange f fallback count 0 index below

theorem arrayExtGetOr ∀ (fallback: a) (first second: Array a)
    (sameSize: first.size = second.size)
    (same: ∀ (index: Nat) => index < first.size → first.getOr index fallback = second.getOr index fallback):
    first = second :=
  Array.toListInjective first second (List.extGetOr fallback first.toList second.toList sameSize same)

--| A list of codes' `exponent`th powers, padded with zeros to `size`, as the transform takes them.
def powers [n: Nat] (codes: List Nat) (size exponent: Nat): Array (Mod n) :=
  Array.fromList ((codes.map (code => Mod.ofNat (Nat.pow code exponent))).padRight size Mod.zero)

theorem powersSize ∀ [n: Nat] (codes: List Nat) (size exponent: Nat)
    (fits: codes.length ≤ size):
    (powers codes size exponent: Array (Mod n)).size = size :=
  let powered := codes.map (code => (Mod.ofNat (Nat.pow code exponent): Mod n))
  let poweredFits: powered.length ≤ size :=
    rewrite List.lengthMap codes (code => (Mod.ofNat (Nat.pow code exponent): Mod n)) then fits
  List.padRightLength powered size Mod.zero poweredFits

theorem atRootsDft ∀ [n: Nat]
    (root: Mod n)
    (codes: List Nat) (size exponent: Nat)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (fits: codes.length ≤ size) (k: Nat)
    (below: k < size):
    (atRoots root size (codes.map (code => Mod.ofNat (Nat.pow code exponent)))).getOr k Mod.zero
      = dft root (powers codes size exponent) k :=
  let sized := powersSize codes size exponent fits
  let sizedPowerOfTwo := rewrite <- sized at powerOfTwo then powerOfTwo
  let sizedHalfTurn := rewrite <- sized at halfTurn then halfTurn
  let sizedBelow := rewrite <- sized at below then below
  transformIsDft root (powers codes size exponent) sizedPowerOfTwo sizedHalfTurn k sizedBelow

--| `Σ a³b - 2a²b² + ab³` over the pairs of codes `shift` apart, wrapping round at `size`.
def combinedCorrelation [n: Nat] (codes: List Nat) (size shift: Nat): Mod n :=
  let squares := correlation size (powers codes size 2) (powers codes size 2) shift
  correlation size (powers codes size 3) (powers codes size 1) shift
    - squares
    - squares
    + correlation size (powers codes size 1) (powers codes size 3) shift

--| `mismatches`'s combination of the transforms at each root, as it computes it.
def spectrum [n: Nat] (root: Mod n) (size: Nat) (codes: List Nat): Array (Mod n) :=
  let powerAtRoots := (exponent: Nat) => atRoots root size (codes.map (code => Mod.ofNat (Nat.pow code exponent)))
  let codes1 := powerAtRoots 1
  let codes2 := powerAtRoots 2
  let codes3 := powerAtRoots 3
  let at := (spectrum: Array (Mod n)) (index: Nat) => spectrum.getOr index Mod.zero
  Array.tabulate size (index =>
    let mirror := mirrored size index
    let squares := at codes2 mirror * at codes2 index
    at codes3 mirror * at codes1 index - squares - squares + at codes1 mirror * at codes3 index)

--| The transform is linear: transforming the combination is combining the transforms.
theorem dftCombination ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (first squares last: Nat → Mod n) (k: Nat):
    dft root (Array.tabulate size (shift => first shift - squares shift - squares shift + last shift)) k
      = dft root (Array.tabulate size first) k
        - dft root (Array.tabulate size squares) k
        - dft root (Array.tabulate size squares) k
        + dft root (Array.tabulate size last) k :=
  ?

--| [`dftMirroredMul`] for arrays of a known size.
theorem dftMirroredMulSized ∀ [n: Nat]
    (root: Mod n)
    (a b: Array (Mod n)) (size: Nat)
    (sized: a.size = size)
    (sameSize: b.size = size)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size) (k: Nat)
    (below: k < size):
    dft root a (mirrored size k) * dft root b k = dft root (Array.tabulate size (correlation size a b)) k :=
  let product :=
    dftMirroredMul root a b
      (rewrite <- sized at powerOfTwo then powerOfTwo)
      (Eq.trans sameSize sized.flipped)
      (rewrite <- sized at halfTurn then halfTurn)
      k
      (rewrite <- sized at below then below)
  rewrite <- sized then product

--| One product in `mismatches`'s combination: a transform read mirrored, times another, is the
--| transform of a correlation.
theorem mirroredProduct ∀ [n: Nat]
    (root: Mod n)
    (codes: List Nat) (size first second: Nat)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (fits: codes.length ≤ size) (k: Nat)
    (below: k < size):
    (atRoots root size (codes.map (code => Mod.ofNat (Nat.pow code first)))).getOr (mirrored size k) Mod.zero
      * (atRoots root size (codes.map (code => Mod.ofNat (Nat.pow code second)))).getOr k Mod.zero
      = dft root (Array.tabulate size (correlation size (powers codes size first) (powers codes size second))) k :=
  let sizedProduct :=
    dftMirroredMulSized root
      (powers codes size first)
      (powers codes size second)
      size
      (powersSize codes size first fits)
      (powersSize codes size second fits)
      powerOfTwo
      halfTurn
      k
      below
  let mirrorBelow := mirroredBelow size k arithmetic
  rewrite atRootsDft root codes size first powerOfTwo halfTurn fits (mirrored size k) mirrorBelow,
      atRootsDft root codes size second powerOfTwo halfTurn fits k below then
    sizedProduct

theorem combinationCong ∀ [n: Nat]
    (first first' squares squares' last last': Mod n)
    (sameFirst: first = first')
    (sameSquares: squares = squares')
    (sameLast: last = last'):
    first - squares - squares + last = first' - squares' - squares' + last' :=
  rewrite sameFirst, sameSquares, sameLast

theorem spectrumIsDft ∀ [n: Nat]
    (root: Mod n)
    (codes: List Nat) (size: Nat)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (fits: codes.length ≤ size) (k: Nat)
    (below: k < size):
    (spectrum root size codes).getOr k Mod.zero = dft root (Array.tabulate size (combinedCorrelation codes size)) k :=
  let product := (first second: Nat) => mirroredProduct root codes size first second powerOfTwo halfTurn fits k below
  let at := (exponent index: Nat) =>
    (atRoots root size (codes.map (code => Mod.ofNat (Nat.pow code exponent)))).getOr index Mod.zero
  let correlated := (first second: Nat) =>
    (correlation size (powers codes size first) (powers codes size second): Nat → Mod n)
  let mirror := mirrored size k
  calc (spectrum root size codes).getOr k Mod.zero
    _ = at 3 mirror * at 1 k - at 2 mirror * at 2 k - at 2 mirror * at 2 k + at 1 mirror * at 3 k :=
      tabulateGetOr size _ k Mod.zero below
    _ = dft root (Array.tabulate size (correlated 3 1)) k
        - dft root (Array.tabulate size (correlated 2 2)) k
        - dft root (Array.tabulate size (correlated 2 2)) k
        + dft root (Array.tabulate size (correlated 1 3)) k :=
      combinationCong _ _ _ _ _ _ (product 3 1) (product 2 2) (product 1 3)
    _ = dft root (Array.tabulate size (combinedCorrelation codes size)) k :=
      (dftCombination root size (correlated 3 1) (correlated 2 2) (correlated 1 3) k).flipped

--| With room for every shift without wrapping, the combined correlations are the mismatch counts.
theorem combinedCorrelationCounts ∀ [n: Nat] (codes: List Nat) (size: Nat)
    (wide: 2 * codes.length - 1 ≤ size) (shift: Nat)
    (below: shift < codes.length):
    (combinedCorrelation codes size shift: Mod n) = Mod.ofNat (mismatchCount codes shift) :=
  ?

--| An array of `size` elements that agree with a transform below `size` is that transform.
theorem isTabulatedDft ∀ [n: Nat]
    (root: Mod n)
    (values transformed: Array (Mod n)) (size: Nat)
    (sized: values.size = size)
    (transformedSize: transformed.size = size)
    (same: ∀ (k: Nat) => k < size → transformed.getOr k Mod.zero = dft root values k):
    transformed = Array.tabulate values.size (dft root values) :=
  let tabulated := Array.tabulate size (dft root values)
  let tabulatedSize: tabulated.size = size := tabulateSize size (dft root values)
  let equal: transformed = tabulated :=
    arrayExtGetOr Mod.zero transformed tabulated (Eq.trans transformedSize tabulatedSize.flipped) (k within =>
      let inRange: k < size := rewrite transformedSize at within then within
      Eq.trans (same k inRange) (tabulateGetOr size (dft root values) k Mod.zero inRange).flipped)
  rewrite sized then equal

theorem spectrumCounts ∀ [n: Nat]
    (root: Mod n)
    (codes: List Nat) (size: Nat)
    (prime: Nat.Prime n)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (invertible: (Mod.inv (Mod.ofNat size: Mod n)).isSome = True)
    (wide: 2 * codes.length - 1 ≤ size) (shift: Nat)
    (below: shift < codes.length):
    (inverseTransform root (spectrum root size codes)).getOr shift Mod.zero = Mod.ofNat (mismatchCount codes shift) :=
  let values := Array.tabulate size (combinedCorrelation codes size)
  let sized: values.size = size := tabulateSize size (combinedCorrelation codes size)
  let fits: codes.length ≤ size := arithmetic
  let asTransform: spectrum root size codes = Array.tabulate values.size (dft root values) :=
    isTabulatedDft root values (spectrum root size codes) size sized (tabulateSize size _) (k inRange =>
      spectrumIsDft root codes size powerOfTwo halfTurn fits k inRange)
  let shiftInRange: shift < size := arithmetic
  let back :=
    inverseTransformDft root values prime
      (rewrite <- sized at powerOfTwo then powerOfTwo)
      (rewrite <- sized at halfTurn then halfTurn)
      (rewrite <- sized at invertible then invertible)
      shift
      (rewrite <- sized at shiftInRange then shiftInRange)
  calc (inverseTransform root (spectrum root size codes)).getOr shift Mod.zero
    _ = (inverseTransform root (Array.tabulate values.size (dft root values))).getOr shift Mod.zero :=
      Eq.cong (transformed => (inverseTransform root transformed).getOr shift Mod.zero) asTransform
    _ = values.getOr shift Mod.zero := back
    _ = combinedCorrelation codes size shift :=
      tabulateGetOr size (combinedCorrelation codes size) shift Mod.zero shiftInRange
    _ = Mod.ofNat (mismatchCount codes shift) := combinedCorrelationCounts codes size wide shift below
