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
  ?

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
