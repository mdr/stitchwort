--| The transform's index arithmetic, for the proof that it computes the transform: reading a
--| transform `mirrored` reads it at the inverse root's powers, and each level's butterflies touch
--| each index exactly once. The bit-reversed order's facts are std's (`Nat.reverseBitsAppend`,
--| `Nat.reverseBitsReverseBits`).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (mirrored)
import Std (Nat)

theorem mirroredBelow ∀ (size index: Nat) (positive: 0 < size): mirrored size index < size :=
  Nat.modLess (size - index) size (zero => arithmetic)

theorem mirroredMirrored ∀ (size index: Nat) (below: index < size): mirrored size (mirrored size index) = index :=
  if zero: index = 0 then rewrite zero, Nat.modSelf size, Nat.modSelf size
  else
    let once: mirrored size index = size - index := Nat.modSmall (size - index) size arithmetic
    let back: size - (size - index) = index := arithmetic
    rewrite once, back then Nat.modSmall index size below

--| An index plus its mirror is a whole number of turns: the root's power at one is the inverse of
--| its power at the other.
theorem mirroredAdds ∀ (size index: Nat) (below: index < size): (index + mirrored size index) % size = 0 :=
  if zero: index = 0 then rewrite zero, Nat.modSelf size then Nat.modSmall 0 size (rewrite zero at below then below)
  else
    let once: mirrored size index = size - index := Nat.modSmall (size - index) size arithmetic
    let whole: index + (size - index) = size := arithmetic
    rewrite once, whole then Nat.modSelf size

--| Butterfly `butterfly` of a level whose blocks are `2 * half` wide works on two indices: `low`
--| in the first half of block `butterfly / half`, and `low + half` in its second half.
theorem butterflyLow ∀ (half butterfly: Nat)
    (positive: 0 < half):
    (butterfly / half * 2 * half + butterfly % half) % (2 * half) = butterfly % half
      ∧ (butterfly / half * 2 * half + butterfly % half) / (2 * half) = butterfly / half :=
  let nonzero: 2 * half ≠ 0 := zero => arithmetic
  let offsetBelow: butterfly % half < 2 * half :=
    let small := Nat.modLess butterfly half (zero => arithmetic)
    arithmetic
  let regrouped: butterfly / half * 2 * half + butterfly % half = butterfly % half + butterfly / half * (2 * half) :=
    algebra
  (
    rewrite regrouped, Nat.modAddMul (butterfly % half) (butterfly / half) (2 * half) then
      Nat.modSmall (butterfly % half) (2 * half) offsetBelow,
    rewrite regrouped,
        Nat.divAddMul (butterfly % half) (butterfly / half) (2 * half),
        Nat.divSmall (butterfly % half) (2 * half) offsetBelow then
      arithmetic
  )

--| Different butterflies of a level touch different indices.
theorem butterfliesDistinct ∀ (half first second: Nat)
    (positive: 0 < half)
    (same: first / half * 2 * half + first % half = second / half * 2 * half + second % half):
    first = second :=
  let (firstOffset, firstBlock) := butterflyLow half first positive
  let (secondOffset, secondBlock) := butterflyLow half second positive
  let offsets: first % half = second % half := rewrite <- firstOffset, <- secondOffset, same
  let blocks: first / half = second / half := rewrite <- firstBlock, <- secondBlock, same
  rewrite Nat.divModEq first half, Nat.divModEq second half, offsets, blocks
