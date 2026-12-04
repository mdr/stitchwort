--| The transform's index arithmetic, for the proof that it computes the transform: reading a
--| transform `mirrored` reads it at the inverse root's powers, the bit-reversed order is a
--| permutation that splits over blocks as the butterflies need, and each level's butterflies touch
--| each index exactly once.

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

theorem reverseBitsBelow ∀ (width n: Nat): Nat.reverseBits width n < Nat.pow 2 width := match width with
  | Zero => byComputing
  | Succ rest =>
    let lower := reverseBitsBelow rest (n / 2)
    let bit: n % 2 < 2 := Nat.modLess n 2 (two => cases)
    rewrite Nat.reverseBitsSucc rest n, Nat.powSucc 2 rest then
      match bitIs: n % 2 with
        | Zero => arithmetic
        | Succ Zero => arithmetic

--| Bit-reversing a number made of a high part above `low` low bits puts the low bits, reversed,
--| on top: the reordering of a block of the input is the reordering of its halves, swapped.
--|
--| Proof idea: by induction on `low`, peeling the lowest bit, which `reverseBits` moves to the top.
theorem reverseBitsSplit ∀ (high low upper lower: Nat)
    (below: lower < Nat.pow 2 low):
    Nat.reverseBits (high + low) (upper * Nat.pow 2 low + lower)
      = Nat.reverseBits low lower * Nat.pow 2 high + Nat.reverseBits high upper :=
  match low with
    | Zero =>
      let empty: lower = 0 := arithmetic
      let times: upper * 1 = upper := arithmetic
      rewrite empty, times then arithmetic
    | Succ rest =>
      let power := Nat.pow 2 rest
      let whole: upper * Nat.pow 2 (Succ rest) + lower = lower + upper * power * 2 :=
        rewrite Nat.powSucc 2 rest then algebra
      let halfBelow: lower / 2 < power := Nat.divLtOfLtMul lower 2 power (rewrite <- Nat.powSucc 2 rest then below)
      let inner := reverseBitsSplit high rest upper (lower / 2) halfBelow
      let swapped: lower / 2 + upper * power = upper * power + lower / 2 := algebra
      rewrite Nat.reverseBitsSucc (high + rest) (upper * Nat.pow 2 (Succ rest) + lower),
          whole,
          Nat.modAddMul lower (upper * power) 2,
          Nat.divAddMul lower (upper * power) 2,
          swapped,
          inner,
          Nat.reverseBitsSucc rest lower,
          Nat.powAdd 2 high rest then
        algebra

--| Bit reversal undoes itself on numbers of `width` bits.
--|
--| Proof idea: split off the lowest bit with [`reverseBitsSplit`] one way, then the reversed rest
--| the other way, and use induction on the rest.
theorem reverseBitsReverseBits ∀ (width n: Nat)
    (below: n < Nat.pow 2 width):
    Nat.reverseBits width (Nat.reverseBits width n) = n :=
  match width with
    | Zero => arithmetic
    | Succ rest =>
      let othersBelow: n / 2 < Nat.pow 2 rest :=
        Nat.divLtOfLtMul n 2 (Nat.pow 2 rest) (rewrite <- Nat.powSucc 2 rest then below)
      let split := reverseBitsSplit 1 rest (n % 2) (Nat.reverseBits rest (n / 2)) (reverseBitsBelow rest (n / 2))
      let widths: 1 + rest = Succ rest := arithmetic
      let oneBit: Nat.reverseBits 1 (n % 2) = n % 2 :=
        rewrite Nat.reverseBitsSucc 0 (n % 2), Nat.modMod n 2 then arithmetic
      rewrite Nat.reverseBitsSucc rest n,
          (rewrite widths at split then split),
          reverseBitsReverseBits rest (n / 2) othersBelow,
          oneBit then
        arithmetic [Nat.divModEq n 2]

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
