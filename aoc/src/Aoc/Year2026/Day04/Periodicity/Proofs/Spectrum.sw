--| What `mismatches` computes, for any prime modulus with a suitable root: the transforms of the
--| codes' powers, combined at each root ([`spectrum`]), are the transform of the combined
--| correlations ([`spectrumIsDft`]), so transforming back gives every shift's mismatch count
--| ([`spectrumCounts`]).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (IsPowerOfTwo, atRoots, inverseTransform, mirrored)
import Std (Array, Eq, List, Mod, Nat)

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

--| The transform of a tabulated array, as a sum over the function.
theorem dftTabulate ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (values: Nat → Mod n) (k: Nat):
    dft root (Array.tabulate size values) k = (0 ..< size).sumBy (j => values j * Mod.pow root (j * k)) :=
  rewrite Array.sizeTabulate size values then
    List.sumByCongRange _ _ 0 size (j low high => rewrite Array.getOrTabulate size values j Mod.zero high)

--| A sum of `first - squares - squares + last` is that combination of the sums.
theorem sumCombination ∀ [n: Nat] (xs: List a)
    (first squares last: a → Mod n):
    xs.sumBy (x => first x - squares x - squares x + last x)
      = xs.sumBy first - xs.sumBy squares - xs.sumBy squares + xs.sumBy last :=
  calc xs.sumBy (x => first x - squares x - squares x + last x)
    _ = xs.sumBy (x => first x + (last x + -Mod.ofNat 2 * squares x)) := List.sumByCong _ _ _ (x =>
      (algebra: first x - squares x - squares x + last x = first x + (last x + -Mod.ofNat 2 * squares x)))
    _ = xs.sumBy first + (xs.sumBy last + -Mod.ofNat 2 * xs.sumBy squares) :=
      rewrite List.sumByAdd xs first _, List.sumByAdd xs last _, Mod.sumByMulLeft xs (-Mod.ofNat 2) squares
    _ = xs.sumBy first - xs.sumBy squares - xs.sumBy squares + xs.sumBy last := algebra

--| The transform is linear: transforming the combination is combining the transforms.
theorem dftCombination ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (first squares last: Nat → Mod n) (k: Nat):
    dft root (Array.tabulate size (shift => first shift - squares shift - squares shift + last shift)) k
      = dft root (Array.tabulate size first) k
        - dft root (Array.tabulate size squares) k
        - dft root (Array.tabulate size squares) k
        + dft root (Array.tabulate size last) k :=
  let power := (j: Nat) => Mod.pow root (j * k)
  calc dft root (Array.tabulate size (shift => first shift - squares shift - squares shift + last shift)) k
    _ = (0 ..< size).sumBy (j => (first j - squares j - squares j + last j) * power j) := dftTabulate root size _ k
    _ = (0 ..< size).sumBy (j => first j * power j - squares j * power j - squares j * power j + last j * power j) :=
      List.sumByCong _ _ _ (j =>
        (algebra: (first j - squares j - squares j + last j) * power j
          = first j * power j - squares j * power j - squares j * power j + last j * power j))
    _ = (0 ..< size).sumBy (j => first j * power j)
        - (0 ..< size).sumBy (j => squares j * power j)
        - (0 ..< size).sumBy (j => squares j * power j)
        + (0 ..< size).sumBy (j => last j * power j) :=
      sumCombination _ (j => first j * power j) (j => squares j * power j) (j => last j * power j)
    _ = dft root (Array.tabulate size first) k
        - dft root (Array.tabulate size squares) k
        - dft root (Array.tabulate size squares) k
        + dft root (Array.tabulate size last) k :=
      rewrite dftTabulate root size first k, dftTabulate root size squares k, dftTabulate root size last k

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
      Array.getOrTabulate size _ k Mod.zero below
    _ = dft root (Array.tabulate size (correlated 3 1)) k
        - dft root (Array.tabulate size (correlated 2 2)) k
        - dft root (Array.tabulate size (correlated 2 2)) k
        + dft root (Array.tabulate size (correlated 1 3)) k :=
      combinationCong _ _ _ _ _ _ (product 3 1) (product 2 2) (product 1 3)
    _ = dft root (Array.tabulate size (combinedCorrelation codes size)) k :=
      (dftCombination root size (correlated 3 1) (correlated 2 2) (correlated 1 3) k).flipped

--| A padded power within the codes: the code's power.
theorem powersWithin ∀ [n: Nat] (codes: List Nat) (size exponent index: Nat)
    (within: index < codes.length):
    (powers codes size exponent: Array (Mod n)).getOr index Mod.zero
      = Mod.pow (Mod.ofNat (codes.getOr index 0)) exponent :=
  let mapped := codes.map (code => (Mod.ofNat (Nat.pow code exponent): Mod n))
  calc (powers codes size exponent: Array (Mod n)).getOr index Mod.zero
    _ = mapped.getOr index Mod.zero := List.getOrPadRight mapped Mod.zero size index
    _ = Mod.ofNat (Nat.pow (codes.getOr index 0) exponent) :=
      List.getOrMapLt codes index 0 Mod.zero within (code => (Mod.ofNat (Nat.pow code exponent): Mod n))
    _ = Mod.pow (Mod.ofNat (codes.getOr index 0)) exponent := Mod.ofNatPow (codes.getOr index 0) exponent

--| Past the codes, the padding: zero.
theorem powersPast ∀ [n: Nat] (codes: List Nat) (size exponent index: Nat)
    (past: codes.length ≤ index):
    (powers codes size exponent: Array (Mod n)).getOr index Mod.zero = Mod.zero :=
  let mapped := codes.map (code => (Mod.ofNat (Nat.pow code exponent): Mod n))
  let longAs: mapped.length ≤ index :=
    rewrite List.lengthMap codes (code => (Mod.ofNat (Nat.pow code exponent): Mod n)) then past
  Eq.trans (List.getOrPadRight mapped Mod.zero size index) (List.getOrPast mapped index Mod.zero longAs)

--| The gap between two codes, squared, is their difference squared.
theorem gapSquared ∀ [n: Nat] (a b: Nat):
    (Mod.ofNat (gap a b): Mod n) * Mod.ofNat (gap a b) = (Mod.ofNat a - Mod.ofNat b) * (Mod.ofNat a - Mod.ofNat b) :=
  match ordered: Nat.leq a b with
    | True =>
      let split: (Mod.ofNat b: Mod n) = Mod.ofNat (b - a) + Mod.ofNat a :=
        rewrite <- Mod.ofNatAdd (b - a) a, (arithmetic [ordered]: b - a + a = b)
      let gapIs: gap a b = b - a := rewrite ordered
      Eq.trans
        (Eq.cong (gapValue => (Mod.ofNat gapValue: Mod n) * Mod.ofNat gapValue) gapIs)
        (algebra [(Mod.ofNat a - Mod.ofNat b - Mod.ofNat (b - a)) * split]: (Mod.ofNat (b - a): Mod n)
          * Mod.ofNat (b - a)
          = (Mod.ofNat a - Mod.ofNat b) * (Mod.ofNat a - Mod.ofNat b))
    | False =>
      let after: b < a := (Nat.leqReadsFalse a b).forward ordered
      let split: (Mod.ofNat a: Mod n) = Mod.ofNat (a - b) + Mod.ofNat b :=
        rewrite <- Mod.ofNatAdd (a - b) b, (arithmetic [after]: a - b + b = a)
      let gapIs: gap a b = a - b := rewrite ordered
      Eq.trans
        (Eq.cong (gapValue => (Mod.ofNat gapValue: Mod n) * Mod.ofNat gapValue) gapIs)
        (algebra [(Mod.ofNat b - Mod.ofNat a - Mod.ofNat (a - b)) * split]: (Mod.ofNat (a - b): Mod n)
          * Mod.ofNat (a - b)
          = (Mod.ofNat a - Mod.ofNat b) * (Mod.ofNat a - Mod.ofNat b))

theorem productsCong ∀ [n: Nat]
    (x3 x2 x1 y3 y2 y1 a3 a2 a1 b3 b2 b1: Mod n)
    (h3: x3 = a3)
    (h2: x2 = a2)
    (h1: x1 = a1)
    (k3: y3 = b3)
    (k2: y2 = b2)
    (k1: y1 = b1):
    x3 * y1 - x2 * y2 - x2 * y2 + x1 * y3 = a3 * b1 - a2 * b2 - a2 * b2 + a1 * b3 :=
  rewrite h3, h2, h1, k3, k2, k1

--| Clifford and Clifford's term, in the modulus: `a³b - 2a²b² + ab³`.
theorem termAsPowers ∀ [n: Nat] (a b: Nat):
    (Mod.ofNat (mismatchTerm a b): Mod n)
      = Mod.pow (Mod.ofNat a) 3 * Mod.pow (Mod.ofNat b) 1
        - Mod.pow (Mod.ofNat a) 2 * Mod.pow (Mod.ofNat b) 2
        - Mod.pow (Mod.ofNat a) 2 * Mod.pow (Mod.ofNat b) 2
        + Mod.pow (Mod.ofNat a) 1 * Mod.pow (Mod.ofNat b) 3 :=
  let squared := gapSquared a b
  let unfolded: (Mod.ofNat (mismatchTerm a b): Mod n) = Mod.ofNat (a * b * gap a b * gap a b) :=
    Eq.cong Mod.ofNat (byComputing: mismatchTerm a b = a * b * gap a b * gap a b)
  algebra [unfolded, Mod.ofNat a * Mod.ofNat b * squared]

--| With room for every shift without wrapping, the combined correlations are the mismatch counts.
theorem combinedCorrelationCounts ∀ [n: Nat] (codes: List Nat) (size: Nat)
    (wide: 2 * codes.length - 1 ≤ size) (shift: Nat)
    (below: shift < codes.length):
    (combinedCorrelation codes size shift: Mod n) = Mod.ofNat (mismatchCount codes shift) :=
  let length := codes.length
  let overlap := length - shift
  let power := (exponent index: Nat) => (powers codes size exponent: Array (Mod n)).getOr index Mod.zero
  let partner := (j: Nat) => (j + shift) % size
  let term := (j: Nat) =>
    power 3 j * power 1 (partner j)
      - power 2 j * power 2 (partner j)
      - power 2 j * power 2 (partner j)
      + power 1 j * power 3 (partner j)
  let inside := (j: Nat) (early: j < overlap) =>
    let partnerIs: partner j = j + shift := Nat.modSmall (j + shift) size arithmetic
    let at := (exponent: Nat) => powersWithin [n := n] codes size exponent j arithmetic
    let across := (exponent: Nat) =>
      Eq.trans (Eq.cong (power exponent) partnerIs) (powersWithin [n := n] codes size exponent (j + shift) arithmetic)
    (Eq.trans
      (productsCong
        (power 3 j)
        (power 2 j)
        (power 1 j)
        (power 3 (partner j))
        (power 2 (partner j))
        (power 1 (partner j))
        (Mod.pow (Mod.ofNat (codes.getOr j 0)) 3)
        (Mod.pow (Mod.ofNat (codes.getOr j 0)) 2)
        (Mod.pow (Mod.ofNat (codes.getOr j 0)) 1)
        (Mod.pow (Mod.ofNat (codes.getOr (j + shift) 0)) 3)
        (Mod.pow (Mod.ofNat (codes.getOr (j + shift) 0)) 2)
        (Mod.pow (Mod.ofNat (codes.getOr (j + shift) 0)) 1)
        (at 3)
        (at 2)
        (at 1)
        (across 3)
        (across 2)
        (across 1))
      (termAsPowers (codes.getOr j 0) (codes.getOr (j + shift) 0)).flipped: term j
      = Mod.ofNat (mismatchTerm (codes.getOr j 0) (codes.getOr (j + shift) 0)))
  let outside := (j: Nat) (member: j ∈ overlap ..< size) =>
    let (late, inRange) := List.memRangeBounds j overlap size member
    (if within: j < length then
      let partnerIs: partner j = j + shift := Nat.modSmall (j + shift) size arithmetic
      let across := (exponent: Nat) =>
        Eq.trans (Eq.cong (power exponent) partnerIs) (powersPast [n := n] codes size exponent (j + shift) arithmetic)
      let same := (exponent: Nat) => (byComputing: power exponent j = power exponent j)
      Eq.trans
        (productsCong
          (power 3 j)
          (power 2 j)
          (power 1 j)
          (power 3 (partner j))
          (power 2 (partner j))
          (power 1 (partner j))
          (power 3 j)
          (power 2 j)
          (power 1 j)
          Mod.zero
          Mod.zero
          Mod.zero
          (same 3)
          (same 2)
          (same 1)
          (across 3)
          (across 2)
          (across 1))
        (algebra: power 3 j * Mod.zero - power 2 j * Mod.zero - power 2 j * Mod.zero + power 1 j * Mod.zero = Mod.zero)
    else
      let at := (exponent: Nat) => powersPast [n := n] codes size exponent j arithmetic
      let same := (exponent: Nat) => (byComputing: power exponent (partner j) = power exponent (partner j))
      Eq.trans
        (productsCong
          (power 3 j)
          (power 2 j)
          (power 1 j)
          (power 3 (partner j))
          (power 2 (partner j))
          (power 1 (partner j))
          Mod.zero
          Mod.zero
          Mod.zero
          (power 3 (partner j))
          (power 2 (partner j))
          (power 1 (partner j))
          (at 3)
          (at 2)
          (at 1)
          (same 3)
          (same 2)
          (same 1))
        (algebra: Mod.zero * power 1 (partner j)
          - Mod.zero * power 2 (partner j)
          - Mod.zero * power 2 (partner j)
          + Mod.zero * power 3 (partner j)
          = Mod.zero): term j = Mod.zero)
  calc (combinedCorrelation codes size shift: Mod n)
    _ = (0 ..< size).sumBy term :=
      (sumCombination (0 ..< size) (j => power 3 j * power 1 (partner j)) (j => power 2 j * power 2 (partner j)) (j =>
        power 1 j * power 3 (partner j))).flipped
    _ = (0 ..< overlap).sumBy term + (overlap ..< size).sumBy term := List.sumByRangeSplit term overlap size arithmetic
    _ = (0 ..< overlap).sumBy term + Mod.zero := rewrite List.sumByEachZero (overlap ..< size) term outside
    _ = (0 ..< overlap).sumBy (j => Mod.ofNat (mismatchTerm (codes.getOr j 0) (codes.getOr (j + shift) 0))) :=
      rewrite Mod.addZero ((0 ..< overlap).sumBy term) then
        List.sumByCongRange _ _ 0 overlap (j low high => inside j high)
    _ = Mod.ofNat (mismatchCount codes shift) :=
      (Mod.ofNatSumBy (0 ..< overlap) (j => mismatchTerm (codes.getOr j 0) (codes.getOr (j + shift) 0))).flipped

--| An array of `size` elements that agree with a transform below `size` is that transform.
theorem isTabulatedDft ∀ [n: Nat]
    (root: Mod n)
    (values transformed: Array (Mod n)) (size: Nat)
    (sized: values.size = size)
    (transformedSize: transformed.size = size)
    (same: ∀ (k: Nat) => k < size → transformed.getOr k Mod.zero = dft root values k):
    transformed = Array.tabulate values.size (dft root values) :=
  let tabulated := Array.tabulate size (dft root values)
  let tabulatedSize: tabulated.size = size := Array.sizeTabulate size (dft root values)
  let equal: transformed = tabulated :=
    arrayExtGetOr Mod.zero transformed tabulated (Eq.trans transformedSize tabulatedSize.flipped) (k within =>
      let inRange: k < size := rewrite transformedSize at within then within
      Eq.trans (same k inRange) (Array.getOrTabulate size (dft root values) k Mod.zero inRange).flipped)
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
  let sized: values.size = size := Array.sizeTabulate size (combinedCorrelation codes size)
  let fits: codes.length ≤ size := arithmetic
  let asTransform: spectrum root size codes = Array.tabulate values.size (dft root values) :=
    isTabulatedDft root values (spectrum root size codes) size sized (Array.sizeTabulate size _) (k inRange =>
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
      Array.getOrTabulate size (combinedCorrelation codes size) shift Mod.zero shiftInRange
    _ = Mod.ofNat (mismatchCount codes shift) := combinedCorrelationCounts codes size wide shift below
