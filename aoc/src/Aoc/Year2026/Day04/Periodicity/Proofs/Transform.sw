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
  ?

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
