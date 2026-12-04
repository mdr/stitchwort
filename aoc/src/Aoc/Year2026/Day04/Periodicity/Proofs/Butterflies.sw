--| The butterflies compute the transform ([`transformIsDft`]). After level `s`, the cell at
--| `c * 2^s + t` holds the transform of `2^s` points of the values that start at the bit-reversed
--| block number and step by `size / 2^s` ([`LevelHolds`]). Each level's butterflies write each
--| cell once, from the cells' old values ([`foldButterflies`]), and merge two halves' transforms
--| into the whole's ([`mergeHalves`]).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Std (Array, Eq, List, Mod, Nat)

--| A fold of butterflies `start` to `start + count - 1`, each of which writes `sum` to its low cell
--| and `difference` to its high cell, `half` above, from the two cells' old values, and leaves every
--| other cell alone. No two butterflies share a cell, so each cell ends up written once, from the
--| values before the fold, or not at all.
theorem foldButterflies ∀ [n: Nat]
    (step: Array (Mod n) → Nat → Array (Mod n))
    (low: Nat → Nat) (half: Nat)
    (sum difference: Mod n → Mod n → Nat → Mod n)
    (keeps: ∀ (array: Array (Mod n)) (butterfly: Nat) => (step array butterfly).size = array.size)
    (writesLow: ∀ (array: Array (Mod n)) (butterfly: Nat) => low butterfly + half < array.size
      → (step array butterfly).getOr (low butterfly) Mod.zero
        = sum (array.getOr (low butterfly) Mod.zero) (array.getOr (low butterfly + half) Mod.zero) butterfly)
    (writesHigh: ∀ (array: Array (Mod n)) (butterfly: Nat) => low butterfly + half < array.size
      → (step array butterfly).getOr (low butterfly + half) Mod.zero
        = difference (array.getOr (low butterfly) Mod.zero) (array.getOr (low butterfly + half) Mod.zero) butterfly)
    (leaves: ∀ (array: Array (Mod n)) (butterfly cell: Nat) => cell ≠ low butterfly
      → cell ≠ low butterfly + half
      → (step array butterfly).getOr cell Mod.zero = array.getOr cell Mod.zero)
    (separate: ∀ (first second: Nat) => first ≠ second → low first ≠ low second ∧ low first ≠ low second + half)
    (count start: Nat)
    (array: Array (Mod n))
    (fits: ∀ (butterfly: Nat) => start ≤ butterfly → butterfly < start + count → low butterfly + half < array.size):
    (∀ (butterfly: Nat) => start ≤ butterfly
      → butterfly < start + count
      → ((List.rangeFrom count start).foldLeft array step).getOr (low butterfly) Mod.zero
        = sum (array.getOr (low butterfly) Mod.zero) (array.getOr (low butterfly + half) Mod.zero) butterfly
        ∧ ((List.rangeFrom count start).foldLeft array step).getOr (low butterfly + half) Mod.zero
          = difference (array.getOr (low butterfly) Mod.zero) (array.getOr (low butterfly + half) Mod.zero) butterfly)
      ∧ (∀ (cell: Nat) => (∀ (butterfly: Nat) => start ≤ butterfly
        → butterfly < start + count
        → cell ≠ low butterfly ∧ cell ≠ low butterfly + half)
        → ((List.rangeFrom count start).foldLeft array step).getOr cell Mod.zero = array.getOr cell Mod.zero) :=
  match count with
    | Zero => ((butterfly early late => (arithmetic: Void).impossible), (cell untouched => byComputing))
    | Succ rest =>
      let next := step array start
      let nextFits := (butterfly: Nat) (early: start + 1 ≤ butterfly) (late: butterfly < start + 1 + rest) =>
        (rewrite keeps array start then fits butterfly arithmetic arithmetic: low butterfly + half < next.size)
      let (later, untouchedLater) :=
        foldButterflies step low half sum difference keeps writesLow writesHigh leaves separate rest
          (start + 1)
          next
          nextFits
      let untouched := (cell: Nat) (away: ∀ (butterfly: Nat) => start ≤ butterfly
        → butterfly < start + Succ rest
        → cell ≠ low butterfly ∧ cell ≠ low butterfly + half) =>
        let (notLow, notHigh) := away start arithmetic arithmetic
        Eq.trans
          (untouchedLater cell (butterfly early late => away butterfly arithmetic arithmetic))
          (leaves array start cell notLow notHigh)
      (
        (butterfly early late =>
          if first: butterfly = start then
            let lowKept := untouchedLater (low start) (other otherEarly otherLate =>
              let apart := separate start other arithmetic
              (apart.left, apart.right))
            let highKept := untouchedLater (low start + half) (other otherEarly otherLate =>
              let apart := separate other start arithmetic
              let lows: low start ≠ low other := (separate start other arithmetic).left
              ((same => apart.right same.flipped), (same => lows arithmetic)))
            let fit := fits start arithmetic arithmetic
            rewrite first then
              (Eq.trans lowKept (writesLow array start fit), Eq.trans highKept (writesHigh array start fit))
          else
            let apart := separate butterfly start first
            let other := separate start butterfly (same => first same.flipped)
            let lowSame: next.getOr (low butterfly) Mod.zero = array.getOr (low butterfly) Mod.zero :=
              leaves array start (low butterfly) apart.left apart.right
            let highSame: next.getOr (low butterfly + half) Mod.zero = array.getOr (low butterfly + half) Mod.zero :=
              leaves array start (low butterfly + half) (same => other.right same.flipped) (same =>
                apart.left arithmetic)
            let (lowWritten, highWritten) := later butterfly arithmetic arithmetic
            let lowFromOld := rewrite lowSame, highSame at lowWritten then lowWritten
            let highFromOld := rewrite lowSame, highSame at highWritten then highWritten
            (lowFromOld, highFromOld)),
        untouched
      )
