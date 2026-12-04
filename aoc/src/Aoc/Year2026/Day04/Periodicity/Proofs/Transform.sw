--| The transform computes what its definition says ([`transformIsDft`]), the inverse transform undoes
--| it ([`inverseTransformDft`]), and a transform read mirrored times another is the transform of a
--| correlation ([`dftMirroredMul`]). Each needs only that the size is a power of two and that the
--| root's `size / 2`th power is -1 ([`HalfTurn`]), in any modulus.

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (IsPowerOfTwo, inverse, inverseTransform, mirrored, transform)
import Std (Array, Eq, List, Mod, Nat)

--| The transform by its definition: the polynomial with coefficients `values` at `root ^ k`.
def dft [n: Nat] (root: Mod n) (values: Array (Mod n)) (k: Nat): Mod n :=
  (0 ..< values.size).sumBy (j => values.getOr j Mod.zero * Mod.pow root (j * k))

--| A root fit for transforms of `size` points, a power of two: its `size / 2`th power is -1, so
--| its order is exactly `size`.
def HalfTurn [n: Nat] (root: Mod n) (size: Nat): Prop := size = 1 ∨ Mod.pow root (size / 2) = -Mod.one

--| `Σ j, a[j] * b[(j + shift) % size]`: `b` laid over `a`, `shift` along, wrapping round.
def correlation [n: Nat] (size: Nat) (a b: Array (Mod n)) (shift: Nat): Mod n :=
  (0 ..< size).sumBy (j => a.getOr j Mod.zero * b.getOr ((j + shift) % size) Mod.zero)

--| The butterflies, on the bit-reversed input, compute the transform.
theorem transformIsDft ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n))
    (powerOfTwo: IsPowerOfTwo values.size)
    (halfTurn: HalfTurn root values.size) (k: Nat)
    (below: k < values.size):
    (transform root values).getOr k Mod.zero = dft root values k :=
  let (width, sizeIs) := powerOfTwo
  let widthIs: Nat.log2 values.size = width := rewrite sizeIs then log2Pow width
  let reordered := Array.tabulate values.size (index => values.getOr (Nat.reverseBits width index) Mod.zero)
  let holds :=
    levelsHold root values width width 0 reordered sizeIs halfTurn arithmetic (initialHolds root values width)
  let allLevels := rewrite (arithmetic: 0 + width = width) at holds then holds
  rewrite transformFold root values, widthIs then finalIsDft root values width _ sizeIs allLevels k below

--| Summed against the mirrored powers, the transform picks out one value, `size` times: the inner
--| sums over the roots are `size` at `shift` and zero elsewhere.
theorem filterDft ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (size shift mirror: Nat)
    (sized: values.size = size)
    (below: shift < size)
    (hit: (0 ..< size).sumBy (k => Mod.pow root (k * (shift + mirror))) = Mod.ofNat size)
    (miss: ∀ (i: Nat) => i < size → i ≠ shift → (0 ..< size).sumBy (k => Mod.pow root (k * (i + mirror))) = Mod.zero):
    (0 ..< size).sumBy (k => dft root values k * Mod.pow root (k * mirror))
      = Mod.ofNat size * values.getOr shift Mod.zero :=
  let v := (i: Nat) => values.getOr i Mod.zero
  let filtered := (i: Nat) => (0 ..< size).sumBy (k => Mod.pow root (k * (i + mirror)))
  calc (0 ..< size).sumBy (k => dft root values k * Mod.pow root (k * mirror))
    _ = (0 ..< size).sumBy (k => (0 ..< size).sumBy (i => v i * Mod.pow root (i * k)) * Mod.pow root (k * mirror)) :=
      List.sumByCong _ _ _ (k => Eq.cong (t => t * Mod.pow root (k * mirror)) (dftSized root values size k sized))
    _ = (0 ..< size).sumBy (k => (0 ..< size).sumBy (i => v i * Mod.pow root (i * k) * Mod.pow root (k * mirror))) :=
      List.sumByCong _ _ _ (k =>
        (Mod.sumByMulRight _ (Mod.pow root (k * mirror)) (i => v i * Mod.pow root (i * k))).flipped)
    _ = (0 ..< size).sumBy (i => (0 ..< size).sumBy (k => v i * Mod.pow root (i * k) * Mod.pow root (k * mirror))) :=
      List.sumBySwap _ _ (k i => v i * Mod.pow root (i * k) * Mod.pow root (k * mirror))
    _ = (0 ..< size).sumBy (i => v i * filtered i) := List.sumByCong _ _ _ (i =>
      Eq.trans
        (List.sumByCong _ _ _ (k =>
          let combined: Mod.pow root (i * k) * Mod.pow root (k * mirror) = Mod.pow root (k * (i + mirror)) :=
            Eq.trans
              (Mod.powAdd root (i * k) (k * mirror)).flipped
              (Eq.cong (Mod.pow root) (algebra: i * k + k * mirror = k * (i + mirror)))
          (algebra [v i * combined]: v i * Mod.pow root (i * k) * Mod.pow root (k * mirror)
            = v i * Mod.pow root (k * (i + mirror)))))
        (Mod.sumByMulLeft _ (v i) (k => Mod.pow root (k * (i + mirror)))))
    _ = v shift * filtered shift :=
      List.sumByRangeSingle (i => v i * filtered i) 0 size shift arithmetic below (j low high apart =>
        (Eq.trans (Eq.cong (t => v j * t) (miss j high apart)) (Mod.mulZero (v j)): v j * filtered j = Mod.zero))
    _ = Mod.ofNat size * v shift := Eq.trans (Eq.cong (t => v shift * t) hit) (Mod.mulComm (v shift) (Mod.ofNat size))

theorem zeroPowSucc ∀ [n: Nat] (e: Nat): Mod.pow (Mod.zero: Mod n) (e + 1) = Mod.zero :=
  Eq.trans (Mod.powSuccStep Mod.zero e) (Mod.zeroMul (Mod.pow Mod.zero e))

--| In a prime modulus, a root with a full turn has an inverse, and their powers cancel.
theorem inverseRoot ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (prime: Nat.Prime n)
    (fullTurn: Mod.pow root size = Mod.one)
    (positive: 0 < size) (e: Nat):
    Mod.pow root e * Mod.pow (inverse root) e = Mod.one :=
  let nonzero: root ≠ Mod.zero := isZero =>
    Mod.oneNeZero prime
      (calc (Mod.one: Mod n)
        _ = Mod.pow root size := fullTurn.flipped
        _ = Mod.pow Mod.zero (size - 1 + 1) :=
          Eq.trans (Eq.cong (r => Mod.pow r size) isZero) (Eq.cong (Mod.pow Mod.zero) (arithmetic: size = size - 1 + 1))
        _ = Mod.zero := zeroPowSucc (size - 1))
  let (j, found, product) := Mod.invPrime prime root nonzero
  let inverseIs: inverse root = j := rewrite found
  rewrite inverseIs then Mod.powInvSome root j found e

--| Past size 1, the size is a power of two with exponent at least 1, and the root's power at half
--| of it is -1.
theorem halfTurnAt ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (big: 1 < size):
    ∃ (m: Nat) => size = Nat.pow 2 (m + 1) ∧ Mod.pow root (Nat.pow 2 m) = -Mod.one :=
  let (width, sizeIs) := powerOfTwo
  let negHalf: Mod.pow root (size / 2) = -Mod.one := match halfTurn with
    | Inl one => (arithmetic [one, big]: Void).impossible
    | Inr turn => turn
  let wide: width ≠ 0 := zero =>
    let one: size = 1 := rewrite sizeIs, zero
    arithmetic [one, big]
  let m := width - 1
  let shape: size = Nat.pow 2 (m + 1) := Eq.trans sizeIs (Eq.cong (Nat.pow 2) (arithmetic: width = width - 1 + 1))
  let doubled: size = 2 * Nat.pow 2 m := Eq.trans shape (Nat.powSucc 2 m)
  let halfIs: size / 2 = Nat.pow 2 m :=
    let regroup: 2 * Nat.pow 2 m = 0 + Nat.pow 2 m * 2 := algebra
    rewrite doubled, regroup, Nat.divAddMul 0 (Nat.pow 2 m) 2
  (m, shape, rewrite halfIs at negHalf then negHalf)

--| The root's powers at `k * e`, summed over a full turn: `size` when `size` divides `e`.
theorem rootSumDivides ∀ [n: Nat]
    (root: Mod n) (size e m: Nat)
    (shape: size = Nat.pow 2 (m + 1))
    (half: Mod.pow root (Nat.pow 2 m) = -Mod.one)
    (divides: Nat.divides size e = True):
    (0 ..< size).sumBy (k => Mod.pow root (k * e)) = Mod.ofNat size :=
  rewrite shape at divides then rewrite shape then Mod.sumPowRootDivides root m e half divides

--| And zero when it doesn't.
theorem rootSumApart ∀ [n: Nat]
    (root: Mod n) (size e m: Nat)
    (shape: size = Nat.pow 2 (m + 1))
    (half: Mod.pow root (Nat.pow 2 m) = -Mod.one)
    (apart: Nat.divides size e = False):
    (0 ..< size).sumBy (k => Mod.pow root (k * e)) = Mod.zero :=
  rewrite shape at apart then rewrite shape then Mod.sumPowRootApart root m e half apart

--| An index other than `shift`, plus `shift`'s mirror, is not a whole number of turns.
theorem mirrorApart ∀ (size shift i: Nat)
    (below: shift < size)
    (within: i < size)
    (apart: i ≠ shift):
    Nat.divides size (i + mirrored size shift) = False :=
  if zero: shift = 0 then
    let mirrorZero: mirrored size shift = 0 := rewrite zero then Nat.modSelf size
    let nonzero: i ≠ 0 := rewrite <- zero then apart
    rewrite mirrorZero then Nat.dividesSmall size (i + 0) arithmetic arithmetic
  else
    let mirrorIs: mirrored size shift = size - shift := Nat.modSmall (size - shift) size arithmetic
    rewrite mirrorIs then
      if early: i < shift then Nat.dividesSmall size (i + (size - shift)) arithmetic arithmetic
      else
        let after: shift ≠ i := same => apart same.flipped
        let regroup: i + (size - shift) = i - shift + size := arithmetic
        rewrite regroup,
            Nat.dividesMod size (i - shift + size),
            Nat.modAddOfModZero (i - shift) size size (Nat.modSelf size),
            <- Nat.dividesMod size (i - shift) then
          Nat.dividesSmall size (i - shift) arithmetic arithmetic

--| Reading an array scaled by `c` reads the value, times `c`.
theorem scaledGetOr ∀ [n: Nat]
    (array: Array (Mod n))
    (c: Mod n) (i: Nat)
    (below: i < array.size):
    (array.map (value => value * c)).getOr i Mod.zero = array.getOr i Mod.zero * c :=
  List.getOrMapLt array.toList i Mod.zero Mod.zero below (value => value * c)

theorem inverseInverts ∀ [n: Nat] (x: Mod n) (invertible: (Mod.inv x).isSome = True): x * inverse x = Mod.one :=
  match found: Mod.inv x with | Some y => Mod.invSome x y found

--| The inverse transform undoes the transform, given what the inverse root's powers are and the
--| filter's two sums.
theorem inverseCore ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (shift mirror: Nat)
    (below: shift < values.size)
    (powerOfTwo: IsPowerOfTwo values.size)
    (invertible: (Mod.inv (Mod.ofNat values.size: Mod n)).isSome = True)
    (halfInverse: HalfTurn (inverse root) values.size)
    (inversePowers: ∀ (k: Nat) => Mod.pow (inverse root) (k * shift) = Mod.pow root (k * mirror))
    (hit: (0 ..< values.size).sumBy (k => Mod.pow root (k * (shift + mirror))) = Mod.ofNat values.size)
    (miss: ∀ (i: Nat) => i < values.size
      → i ≠ shift
      → (0 ..< values.size).sumBy (k => Mod.pow root (k * (i + mirror))) = Mod.zero):
    (inverseTransform root (Array.tabulate values.size (dft root values))).getOr shift Mod.zero
      = values.getOr shift Mod.zero :=
  let size := values.size
  let spectrum := Array.tabulate size (dft root values)
  let sized: spectrum.size = size := Array.sizeTabulate size (dft root values)
  let scale := inverse (Mod.ofNat spectrum.size: Mod n)
  let scaleIs: scale = inverse (Mod.ofNat size) := Eq.cong (count => inverse (Mod.ofNat count: Mod n)) sized
  let transformed := transform (inverse root) spectrum
  let transformedBelow: shift < transformed.size := rewrite transformSize (inverse root) spectrum, sized then below
  let powerSpectrum: IsPowerOfTwo spectrum.size := rewrite sized then powerOfTwo
  let halfSpectrum: HalfTurn (inverse root) spectrum.size := rewrite sized then halfInverse
  let belowSpectrum: shift < spectrum.size := rewrite sized then below
  let undo := inverseInverts (Mod.ofNat size) invertible
  calc (inverseTransform root spectrum).getOr shift Mod.zero
    _ = transformed.getOr shift Mod.zero * scale := scaledGetOr transformed scale shift transformedBelow
    _ = dft (inverse root) spectrum shift * scale :=
      Eq.cong (t => t * scale) (transformIsDft (inverse root) spectrum powerSpectrum halfSpectrum shift belowSpectrum)
    _ = (0 ..< size).sumBy (k => spectrum.getOr k Mod.zero * Mod.pow (inverse root) (k * shift))
        * inverse (Mod.ofNat size) := rewrite dftSized (inverse root) spectrum size shift sized, scaleIs
    _ = (0 ..< size).sumBy (k => dft root values k * Mod.pow root (k * mirror)) * inverse (Mod.ofNat size) :=
      Eq.cong
        (t => t * inverse (Mod.ofNat size))
        (List.sumByCongRange _ _ 0 size (k low high =>
          rewrite Array.getOrTabulate size (dft root values) k Mod.zero high, inversePowers k))
    _ = Mod.ofNat size * values.getOr shift Mod.zero * inverse (Mod.ofNat size) :=
      rewrite filterDft root values size shift mirror byComputing below hit miss
    _ = values.getOr shift Mod.zero := algebra [values.getOr shift Mod.zero * undo]

--| Transforming back, with the inverse root and divided by the size, gives the values again.
theorem inverseTransformDft ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n))
    (prime: Nat.Prime n)
    (powerOfTwo: IsPowerOfTwo values.size)
    (halfTurn: HalfTurn root values.size)
    (invertible: (Mod.inv (Mod.ofNat values.size: Mod n)).isSome = True) (shift: Nat)
    (below: shift < values.size):
    (inverseTransform root (Array.tabulate values.size (dft root values))).getOr shift Mod.zero
      = values.getOr shift Mod.zero :=
  let size := values.size
  let mirror := mirrored size shift
  let positive: 0 < size := arithmetic
  if one: size = 1 then
    let start: shift = 0 := arithmetic
    let mirrorZero: mirror = 0 := rewrite start then Nat.modSelf size
    let inversePowers := (k: Nat) =>
      (rewrite mirrorZero, start, (arithmetic: k * 0 = 0), Mod.powZero (inverse root): Mod.pow
        (inverse root)
        (k * shift)
        = Mod.pow root (k * mirror))
    let hit: (0 ..< size).sumBy (k => Mod.pow root (k * (shift + mirror))) = Mod.ofNat size :=
      rewrite mirrorZero, start then
        calc (0 ..< size).sumBy (k => Mod.pow root (k * (0 + 0)))
          _ = Mod.pow root (0 * (0 + 0)) :=
            List.sumByRangeSingle (k => Mod.pow root (k * (0 + 0))) 0 size 0 arithmetic positive (k low high apart =>
              (apart (arithmetic: k = 0)).impossible)
          _ = Mod.one := Eq.trans (Eq.cong (Mod.pow root) (arithmetic: 0 * (0 + 0) = 0)) (Mod.powZero root)
          _ = Mod.ofNat size := rewrite one then algebra
    let miss := (i: Nat) (within: i < size) (apart: i ≠ shift) =>
      ((apart (arithmetic: i = shift)).impossible: (0 ..< size).sumBy (k => Mod.pow root (k * (i + mirror))) = Mod.zero)
    inverseCore root values shift mirror below powerOfTwo invertible (Inl one) inversePowers hit miss
  else
    let big: 1 < size := arithmetic
    let fullTurn := fullTurnOf root size powerOfTwo halfTurn big
    let inverted := inverseRoot root size prime fullTurn positive
    let (m, shape, half) := halfTurnAt root size powerOfTwo halfTurn big
    let halfInverse: HalfTurn (inverse root) size := match halfTurn with
      | Inl one => (arithmetic [one, big]: Void).impossible
      | Inr turn =>
        let cancels := inverted (size / 2)
        Inr (algebra [(-Mod.one) * cancels, Mod.pow (inverse root) (size / 2) * turn])
    let cancel: Mod.pow root shift * Mod.pow root mirror = Mod.one := calc Mod.pow root shift * Mod.pow root mirror
      _ = Mod.pow root ((shift + mirror) * 1) :=
        Eq.trans
          (Mod.powAdd root shift mirror).flipped
          (Eq.cong (Mod.pow root) (algebra: shift + mirror = (shift + mirror) * 1))
      _ = Mod.pow root ((shift + mirror) % size * 1) := (powPeriodic root size (shift + mirror) 1 fullTurn).flipped
      _ = Mod.pow root (0 * 1) := Eq.cong (turns => Mod.pow root (turns * 1)) (mirroredAdds size shift below)
      _ = Mod.one := Eq.trans (Eq.cong (Mod.pow root) (arithmetic: 0 * 1 = 0)) (Mod.powZero root)
    let back: Mod.pow (inverse root) shift = Mod.pow root mirror :=
      let undone := inverted shift
      algebra [Mod.pow root mirror * undone, (-Mod.pow (inverse root) shift) * cancel]
    let inversePowers := (k: Nat) =>
      (calc Mod.pow (inverse root) (k * shift)
        _ = Mod.pow (Mod.pow (inverse root) shift) k :=
          Eq.trans
            (Eq.cong (Mod.pow (inverse root)) (algebra: k * shift = shift * k))
            (Mod.powMul (inverse root) shift k)
        _ = Mod.pow (Mod.pow root mirror) k := Eq.cong (base => Mod.pow base k) back
        _ = Mod.pow root (k * mirror) :=
          Eq.trans
            (Mod.powMul root mirror k).flipped
            (Eq.cong (Mod.pow root) (algebra: mirror * k = k * mirror)): Mod.pow (inverse root) (k * shift)
        = Mod.pow root (k * mirror))
    let hitDivides: Nat.divides size (shift + mirror) = True :=
      rewrite Nat.dividesMod size (shift + mirror), mirroredAdds size shift below
    let miss := (i: Nat) (within: i < size) (apart: i ≠ shift) =>
      rootSumApart root size (i + mirror) m shape half (mirrorApart size shift i below within apart)
    inverseCore root values shift mirror below powerOfTwo invertible halfInverse inversePowers
      (rootSumDivides root size (shift + mirror) m shape half hitDivides)
      miss

--| The transform of a tabulated array, as a sum over the function.
theorem dftTabulate ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (values: Nat → Mod n) (k: Nat):
    dft root (Array.tabulate size values) k = (0 ..< size).sumBy (j => values j * Mod.pow root (j * k)) :=
  rewrite Array.sizeTabulate size values then
    List.sumByCongRange _ _ 0 size (j low high => rewrite Array.getOrTabulate size values j Mod.zero high)

--| The transform of an array of a known size.
theorem dftSized ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (size k: Nat)
    (sized: values.size = size):
    dft root values k = (0 ..< size).sumBy (j => values.getOr j Mod.zero * Mod.pow root (j * k)) :=
  rewrite <- sized

--| A root whose `size / 2`th power is -1 has `size`th power 1, when the size is past 1.
theorem fullTurnOf ∀ [n: Nat]
    (root: Mod n) (size: Nat)
    (powerOfTwo: IsPowerOfTwo size)
    (halfTurn: HalfTurn root size)
    (big: 1 < size):
    Mod.pow root size = Mod.one :=
  let (width, sizeIs) := powerOfTwo
  let negHalf: Mod.pow root (size / 2) = -Mod.one := match halfTurn with
    | Inl one => (arithmetic [one, big]: Void).impossible
    | Inr turn => turn
  let wide: width ≠ 0 := zero =>
    let one: size = 1 := rewrite sizeIs, zero
    arithmetic [one, big]
  let half := Nat.pow 2 (width - 1)
  let shape: size = 2 * half := calc size
    _ = Nat.pow 2 width := sizeIs
    _ = Nat.pow 2 (width - 1 + 1) := Eq.cong (exponent => Nat.pow 2 exponent) (arithmetic: width = width - 1 + 1)
    _ = half * Nat.pow 2 1 := Nat.powAdd 2 (width - 1) 1
    _ = 2 * half := algebra
  let halved: size / 2 * 2 = size :=
    let regroup: 2 * half = 0 + half * 2 := algebra
    rewrite shape, regroup, Nat.divAddMul 0 half 2 then algebra
  let doubled: Mod.pow root (size / 2 * 2) = Mod.one :=
    rewrite Mod.powMul root (size / 2) 2, negHalf then Mod.negOnePowEven 1
  rewrite halved at doubled then doubled

--| With a full turn, a power depends only on the exponent's index modulo the size.
theorem powPeriodic ∀ [n: Nat]
    (root: Mod n) (size index k: Nat)
    (fullTurn: Mod.pow root size = Mod.one):
    Mod.pow root (index % size * k) = Mod.pow root (index * k) :=
  let turns := index / size * k
  Eq.flipped
    (calc Mod.pow root (index * k)
      _ = Mod.pow root ((index / size * size + index % size) * k) :=
        Eq.cong (whole => Mod.pow root (whole * k)) (Nat.divModEq index size)
      _ = Mod.pow root (size * turns + index % size * k) :=
        Eq.cong (Mod.pow root) (algebra: (index / size * size + index % size) * k = size * turns + index % size * k)
      _ = Mod.pow (Mod.pow root size) turns * Mod.pow root (index % size * k) :=
        rewrite Mod.powAdd root (size * turns) (index % size * k), Mod.powMul root size turns
      _ = Mod.pow root (index % size * k) := rewrite fullTurn, Mod.onePow turns then algebra)

--| Read along from `shift`, the transform of `b` at `k` is the transform itself, turned back by
--| `shift` steps: `mirror` undoes `k`.
theorem shiftedDft ∀ [n: Nat]
    (root: Mod n)
    (b: Array (Mod n)) (size k mirror shift: Nat)
    (period: ∀ (index: Nat) => Mod.pow root (index % size * k) = Mod.pow root (index * k))
    (cancel: ∀ (j: Nat) => Mod.pow root (j * mirror) * Mod.pow root (j * k) = Mod.one):
    (0 ..< size).sumBy (s => b.getOr ((shift + s) % size) Mod.zero * Mod.pow root (s * k))
      = (0 ..< size).sumBy (l => b.getOr l Mod.zero * Mod.pow root (l * k)) * Mod.pow root (shift * mirror) :=
  let f := (l: Nat) => b.getOr l Mod.zero * Mod.pow root (l * k)
  let back := Mod.pow root (shift * mirror)
  let term := (s: Nat) =>
    let read := b.getOr ((s + shift) % size) Mod.zero
    let along: Mod.pow root ((s + shift) % size * k) = Mod.pow root (s * k) * Mod.pow root (shift * k) :=
      rewrite period (s + shift), (algebra: (s + shift) * k = s * k + shift * k), Mod.powAdd root (s * k) (shift * k)
    let undone := cancel shift
    (rewrite Nat.addComm shift s then algebra [read * Mod.pow root (s * k) * undone, read * back * along]: b.getOr
      ((shift + s) % size)
      Mod.zero
      * Mod.pow root (s * k)
      = f ((s + shift) % size) * back)
  calc (0 ..< size).sumBy (s => b.getOr ((shift + s) % size) Mod.zero * Mod.pow root (s * k))
    _ = (0 ..< size).sumBy (s => f ((s + shift) % size) * back) := List.sumByCong _ _ _ term
    _ = (0 ..< size).sumBy (s => f ((s + shift) % size)) * back :=
      Mod.sumByMulRight _ back (s => f ((s + shift) % size))
    _ = (0 ..< size).sumBy f * back := rewrite List.sumByRangeRotate f size shift

--| A transform at `mirror` times one at `k` is the transform of the correlation at `k`, for any
--| root whose powers repeat every `size` steps at `k` and where `mirror` undoes `k`.
theorem correlationDft ∀ [n: Nat]
    (root: Mod n)
    (a b: Array (Mod n)) (size k mirror: Nat)
    (sizeA: a.size = size)
    (sizeB: b.size = size)
    (period: ∀ (index: Nat) => Mod.pow root (index % size * k) = Mod.pow root (index * k))
    (cancel: ∀ (j: Nat) => Mod.pow root (j * mirror) * Mod.pow root (j * k) = Mod.one):
    dft root a mirror * dft root b k = dft root (Array.tabulate size (correlation size a b)) k :=
  let at := (j: Nat) => a.getOr j Mod.zero
  let partner := (j s: Nat) => b.getOr ((j + s) % size) Mod.zero
  let power := (e: Nat) => Mod.pow root e
  let whole := (0 ..< size).sumBy (l => b.getOr l Mod.zero * power (l * k))
  Eq.flipped
    (calc dft root (Array.tabulate size (correlation size a b)) k
      _ = (0 ..< size).sumBy (s => (0 ..< size).sumBy (j => at j * partner j s) * power (s * k)) :=
        dftTabulate root size (correlation size a b) k
      _ = (0 ..< size).sumBy (s => (0 ..< size).sumBy (j => at j * partner j s * power (s * k))) :=
        List.sumByCong _ _ _ (s => (Mod.sumByMulRight _ (power (s * k)) (j => at j * partner j s)).flipped)
      _ = (0 ..< size).sumBy (j => (0 ..< size).sumBy (s => at j * partner j s * power (s * k))) :=
        List.sumBySwap _ _ (s j => at j * partner j s * power (s * k))
      _ = (0 ..< size).sumBy (j => at j * (0 ..< size).sumBy (s => partner j s * power (s * k))) :=
        List.sumByCong _ _ _ (j =>
          Eq.trans
            (List.sumByCong _ _ _ (s =>
              (algebra: at j * partner j s * power (s * k) = at j * (partner j s * power (s * k)))))
            (Mod.sumByMulLeft _ (at j) (s => partner j s * power (s * k))))
      _ = (0 ..< size).sumBy (j => at j * power (j * mirror) * whole) := List.sumByCong _ _ _ (j =>
        rewrite shiftedDft root b size k mirror j period cancel then
          (algebra: at j * (whole * power (j * mirror)) = at j * power (j * mirror) * whole))
      _ = (0 ..< size).sumBy (j => at j * power (j * mirror)) * whole := Mod.sumByMulRight _ whole _
      _ = dft root a mirror * dft root b k := rewrite dftSized root a size mirror sizeA, dftSized root b size k sizeB)

--| One transform read at mirrored points, times another, is the transform of their correlation:
--| reading at `size - k` is reading at the inverse root's `k`th power.
theorem dftMirroredMul ∀ [n: Nat]
    (root: Mod n)
    (a b: Array (Mod n))
    (powerOfTwo: IsPowerOfTwo a.size)
    (sameSize: b.size = a.size)
    (halfTurn: HalfTurn root a.size) (k: Nat)
    (below: k < a.size):
    dft root a (mirrored a.size k) * dft root b k = dft root (Array.tabulate a.size (correlation a.size a b)) k :=
  let size := a.size
  let mirror := mirrored size k
  if zero: k = 0 then
    let mirrorZero: mirror = 0 := rewrite zero then Nat.modSelf size
    let period := (index: Nat) =>
      (rewrite zero, (arithmetic: index % size * 0 = 0), (arithmetic: index * 0 = 0): Mod.pow root (index % size * k)
        = Mod.pow root (index * k))
    let cancel := (j: Nat) =>
      (rewrite mirrorZero, zero, (arithmetic: j * 0 = 0), Mod.powZero root then algebra: Mod.pow root (j * mirror)
        * Mod.pow root (j * k)
        = Mod.one)
    correlationDft root a b size k mirror byComputing sameSize period cancel
  else
    let fullTurn := fullTurnOf root size powerOfTwo halfTurn arithmetic
    let mirrorIs: mirror = size - k := Nat.modSmall (size - k) size arithmetic
    let turnsBack: mirror + k = size := rewrite mirrorIs then arithmetic
    let cancel := (j: Nat) =>
      (calc Mod.pow root (j * mirror) * Mod.pow root (j * k)
        _ = Mod.pow root (j * mirror + j * k) := (Mod.powAdd root (j * mirror) (j * k)).flipped
        _ = Mod.pow root ((mirror + k) * j) := Eq.cong (Mod.pow root) (algebra: j * mirror + j * k = (mirror + k) * j)
        _ = Mod.pow root (size * j) := Eq.cong (turn => Mod.pow root (turn * j)) turnsBack
        _ = Mod.one := rewrite Mod.powMul root size j, fullTurn then Mod.onePow j: Mod.pow root (j * mirror)
        * Mod.pow root (j * k)
        = Mod.one)
    correlationDft root a b size k mirror byComputing sameSize (index => powPeriodic root size index k fullTurn) cancel

--| A fold whose every step keeps an array's size keeps its size.
theorem foldKeepsSize ∀ (items: List b) (start: Array a) (step: Array a → b → Array a)
    (keeps: ∀ (array: Array a) (item: b) => (step array item).size = array.size):
    (items.foldLeft start step).size = start.size :=
  match items with
    | [] => byComputing
    | [item, ..rest] => Eq.trans (foldKeepsSize rest (step start item) step keeps) (keeps start item)

theorem transformSize ∀ [n: Nat] (root: Mod n) (values: Array (Mod n)): (transform root values).size = values.size :=
  let levels := foldKeepsSize _ _ _ (array level =>
    foldKeepsSize _ array _ (before butterfly => Eq.trans (Array.sizeSet _ _ _) (Array.sizeSet _ _ _)))
  Eq.trans levels (Array.sizeTabulate values.size _)

theorem inverseTransformSize ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)):
    (inverseTransform root values).size = values.size :=
  Eq.trans (Array.sizeMap _ _) (transformSize (inverse root) values)
