--| The butterflies compute the transform ([`transformIsDft`]). After level `s`, the cell at
--| `c * 2^s + t` holds the transform of `2^s` points of the values that start at the bit-reversed
--| block number and step by `size / 2^s` ([`LevelHolds`]). Each level's butterflies write each
--| cell once, from the cells' old values ([`foldButterflies`]), and merge two halves' transforms
--| into the whole's ([`mergeHalves`]).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04.Periodicity (transform)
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

theorem getOrPushBefore ∀ (array: Array a) (value: a) (index: Nat) (fallback: a)
    (below: index < array.size):
    (array.push value).getOr index fallback = array.getOr index fallback :=
  rewrite Array.getOrGet (array.push value) index fallback,
      Array.getPush array value index below,
      Array.getOrGet array index fallback

theorem getOrPushLast ∀ (array: Array a) (value fallback: a): (array.push value).getOr array.size fallback = value :=
  rewrite Array.getOrGet (array.push value) array.size fallback, Array.getPushLast array value

--| `transform`'s table of the root's powers, built by pushing each power times the root: from a
--| table of the first `start` powers, `count` pushes give the first `start + count`.
theorem powersTable ∀ [n: Nat]
    (root: Mod n) (count start: Nat)
    (table: Array (Mod n))
    (sized: table.size = start)
    (positive: 0 < start)
    (holds: ∀ (index: Nat) => index < start → table.getOr index Mod.one = Mod.pow root index):
    ((List.rangeFrom count start).foldLeft table (powers _ =>
      powers.push (powers.getOr (powers.size - 1) Mod.one * root))).size
      = start + count
      ∧ (∀ (index: Nat) => index < start + count
        → ((List.rangeFrom count start).foldLeft table (powers _ =>
              powers.push (powers.getOr (powers.size - 1) Mod.one * root))).getOr index Mod.one
          = Mod.pow root index) :=
  match count with
    | Zero => ((rewrite sized), ((index: Nat) (below: index < start + 0) => holds index arithmetic))
    | Succ rest =>
      let next := table.push (table.getOr (table.size - 1) Mod.one * root)
      let nextSized: next.size = start + 1 := rewrite Array.sizePush table _, sized
      let last: table.getOr (start - 1) Mod.one * root = Mod.pow root start :=
        let previous := holds (start - 1) arithmetic
        let back: start - 1 + 1 = start := arithmetic
        calc table.getOr (start - 1) Mod.one * root
          _ = Mod.pow root (start - 1) * root := Eq.cong (power => power * root) previous
          _ = root * Mod.pow root (start - 1) := Mod.mulComm _ _
          _ = Mod.pow root (start - 1 + 1) := (Mod.powSucc root (start - 1)).flipped
          _ = Mod.pow root start := Eq.cong (power => Mod.pow root power) back
      let nextHolds := (index: Nat) (below: index < start + 1) =>
        (if early: index < start then
          rewrite getOrPushBefore table _ index Mod.one (rewrite sized then early) then holds index early
        else
          let at: index = table.size := arithmetic [sized]
          rewrite at, getOrPushLast table _ Mod.one, sized then last: next.getOr index Mod.one = Mod.pow root index)
      let (laterSized, laterHolds) := powersTable root rest (start + 1) next nextSized arithmetic nextHolds
      (rewrite laterSized then arithmetic, (index below => laterHolds index arithmetic))

--| `transform`'s table of the root's powers.
def rootPowers [n: Nat] (root: Mod n) (size: Nat): Array (Mod n) :=
  (1 ..< size / 2).foldLeft (Array.fromList [Mod.one]) (powers _ =>
    powers.push (powers.getOr (powers.size - 1) Mod.one * root))

--| The cell a butterfly writes in the first half of its block.
def lowCell (half butterfly: Nat): Nat := butterfly / half * 2 * half + butterfly % half

--| One of `transform`'s butterflies.
def butterflyStep [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)) (butterfly: Nat):
    Array (Mod n) :=
  let size := values.size
  let stride := size / (2 * half)
  let offset := butterfly % half
  let low := butterfly / half * 2 * half + offset
  let high := low + half
  let u := array.getOr low Mod.zero
  let v := array.getOr high Mod.zero * (rootPowers root size).getOr (offset * stride) Mod.one
  (array.set low (u + v)).set high (u - v)

theorem butterfliesFold ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)):
    transform.butterflies root values half array
      = (List.rangeFrom (values.size / 2) 0).foldLeft array (butterflyStep root values half) :=
  byComputing

--| Different butterflies' cells are different: a low cell sits in the first half of its block and
--| a high cell in the second.
theorem lowCellApart ∀ (half first second: Nat)
    (positive: 0 < half)
    (different: first ≠ second):
    lowCell half first ≠ lowCell half second ∧ lowCell half first ≠ lowCell half second + half :=
  let lows: lowCell half first ≠ lowCell half second := same =>
    different (butterfliesDistinct half first second positive same)
  let crossed: lowCell half first ≠ lowCell half second + half := same =>
    let firstOffset := (butterflyLow half first positive).left
    let firstSmall := Nat.modLess first half (zero => arithmetic)
    let secondSmall := Nat.modLess second half (zero => arithmetic)
    let regrouped: second / half * 2 * half + second % half + half
      = second % half + half + second / half * (2 * half) :=
      algebra
    let highOffset: (second / half * 2 * half + second % half + half) % (2 * half) = second % half + half :=
      rewrite regrouped, Nat.modAddMul (second % half + half) (second / half) (2 * half) then
        Nat.modSmall (second % half + half) (2 * half) arithmetic
    let equalOffsets: (first / half * 2 * half + first % half) % (2 * half)
      = (second / half * 2 * half + second % half + half) % (2 * half) :=
      Eq.cong (cell => cell % (2 * half)) same
    arithmetic [firstOffset, highOffset, equalOffsets, firstSmall]
  (lows, crossed)

theorem stepKeeps ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)) (butterfly: Nat):
    (butterflyStep root values half array butterfly).size = array.size :=
  Eq.trans (Array.sizeSet _ _ _) (Array.sizeSet _ _ _)

theorem stepWritesLow ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)) (butterfly: Nat)
    (positive: 0 < half)
    (fits: lowCell half butterfly + half < array.size):
    (butterflyStep root values half array butterfly).getOr (lowCell half butterfly) Mod.zero
      = array.getOr (lowCell half butterfly) Mod.zero
        + array.getOr (lowCell half butterfly + half) Mod.zero
          * (rootPowers root values.size).getOr (butterfly % half * (values.size / (2 * half))) Mod.one :=
  let apart: lowCell half butterfly ≠ lowCell half butterfly + half := same => arithmetic
  Eq.trans (Array.getOrSetOther _ _ _ _ _ apart) (Array.getOrSet _ _ _ _ arithmetic)

theorem stepWritesHigh ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)) (butterfly: Nat)
    (fits: lowCell half butterfly + half < array.size):
    (butterflyStep root values half array butterfly).getOr (lowCell half butterfly + half) Mod.zero
      = array.getOr (lowCell half butterfly) Mod.zero
        - array.getOr (lowCell half butterfly + half) Mod.zero
          * (rootPowers root values.size).getOr (butterfly % half * (values.size / (2 * half))) Mod.one :=
  Array.getOrSet _ _ _ _ (rewrite Array.sizeSet _ _ _ then fits)

theorem stepLeaves ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)) (butterfly cell: Nat)
    (notLow: cell ≠ lowCell half butterfly)
    (notHigh: cell ≠ lowCell half butterfly + half):
    (butterflyStep root values half array butterfly).getOr cell Mod.zero = array.getOr cell Mod.zero :=
  Eq.trans (Array.getOrSetOther _ _ _ _ _ notHigh) (Array.getOrSetOther _ _ _ _ _ notLow)

--| Butterfly `offset + block * half` writes cell `offset` of block `block`'s first half.
theorem splitButterfly ∀ (half block offset: Nat)
    (positive: 0 < half)
    (small: offset < half):
    lowCell half (offset + block * half) = block * (2 * half) + offset ∧ (offset + block * half) % half = offset :=
  let ok: half ≠ 0 := zero => arithmetic
  let quotient: (offset + block * half) / half = block :=
    rewrite Nat.divAddMul offset block half, Nat.divSmall offset half small then arithmetic
  let remainder: (offset + block * half) % half = offset :=
    rewrite Nat.modAddMul offset block half then Nat.modSmall offset half small
  let regrouped: block * 2 * half + offset = block * (2 * half) + offset := algebra
  let low: (offset + block * half) / half * 2 * half + (offset + block * half) % half = block * (2 * half) + offset :=
    rewrite remainder, quotient then regrouped
  (low, remainder)

--| A level's butterflies, cell by cell: a cell in the first half of its block gets its old value
--| plus the twiddled value half a block on, and a cell in the second half gets the value half a
--| block back minus its own, twiddled. The size is `2 * half * count`: `count` blocks.
theorem levelCells ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half count: Nat)
    (array: Array (Mod n))
    (positive: 0 < half)
    (shape: values.size = 2 * half * count)
    (sized: array.size = values.size) (cell: Nat)
    (below: cell < values.size):
    (cell % (2 * half) < half
      → (transform.butterflies root values half array).getOr cell Mod.zero
        = array.getOr cell Mod.zero
          + array.getOr (cell + half) Mod.zero
            * (rootPowers root values.size).getOr (cell % (2 * half) * count) Mod.one)
      ∧ (half ≤ cell % (2 * half)
        → (transform.butterflies root values half array).getOr cell Mod.zero
          = array.getOr (cell - half) Mod.zero
            - array.getOr cell Mod.zero
              * (rootPowers root values.size).getOr ((cell % (2 * half) - half) * count) Mod.one) :=
  let ok: half ≠ 0 := zero => arithmetic
  let wide: 2 * half ≠ 0 := zero => arithmetic
  let strideIs: values.size / (2 * half) = count :=
    let regroup: 2 * half * count = 0 + count * (2 * half) := algebra
    rewrite shape, regroup, Nat.divAddMul 0 count (2 * half)
  let halfSizeIs: values.size / 2 = half * count :=
    let regroup: 2 * half * count = 0 + half * count * 2 := algebra
    rewrite shape, regroup, Nat.divAddMul 0 (half * count) 2
  let fits := (butterfly: Nat) (early: 0 ≤ butterfly) (late: butterfly < 0 + values.size / 2) =>
    let block := butterfly / half
    let blockBelow: block < count := Nat.divLtOfLtMul butterfly half count arithmetic [halfSizeIs]
    let offsetSmall := Nat.modLess butterfly half ok
    let blocks := Nat.leMulRight (block + 1) count (2 * half) arithmetic
    let spread: (block + 1) * (2 * half) = block * 2 * half + 2 * half := algebra
    let total: count * (2 * half) = 2 * half * count := algebra
    (arithmetic [blocks, spread, total, offsetSmall, sized, shape]: lowCell half butterfly + half < array.size)
  let sum := (low high: Mod n) (butterfly: Nat) =>
    low + high * (rootPowers root values.size).getOr (butterfly % half * (values.size / (2 * half))) Mod.one
  let difference := (low high: Mod n) (butterfly: Nat) =>
    low - high * (rootPowers root values.size).getOr (butterfly % half * (values.size / (2 * half))) Mod.one
  let (written, _) :=
    foldButterflies
      (butterflyStep root values half)
      (lowCell half)
      half
      sum
      difference
      (stepKeeps root values half)
      (step butterfly fit => stepWritesLow root values half step butterfly positive fit)
      (step butterfly fit => stepWritesHigh root values half step butterfly fit)
      (stepLeaves root values half)
      (first second different => lowCellApart half first second positive different)
      (values.size / 2)
      0
      array
      fits
  let block := cell / (2 * half)
  let offset := cell % (2 * half)
  let whole: cell = block * (2 * half) + offset := Nat.divModEq cell (2 * half)
  let blockBelow: block < count := Nat.divLtOfLtMul cell (2 * half) count arithmetic [shape]
  let blockRoom := Nat.leMulRight (block + 1) count half arithmetic
  let blockSpread: (block + 1) * half = block * half + half := algebra
  let total: count * half = half * count := algebra
  let folded := butterfliesFold root values half array
  (
    (first =>
      let (low, remainder) := splitButterfly half block offset positive first
      let lowIs: lowCell half (offset + block * half) = cell := arithmetic [low, whole]
      let inRange: offset + block * half < 0 + values.size / 2 := arithmetic [halfSizeIs, blockRoom, blockSpread, total]
      let (lowWritten, _) := written (offset + block * half) arithmetic inRange
      let butterfly := offset + block * half
      calc (transform.butterflies root values half array).getOr cell Mod.zero
        _ = ((List.rangeFrom (values.size / 2) 0).foldLeft array (butterflyStep root values half)).getOr
            (lowCell half butterfly)
            Mod.zero := rewrite folded, lowIs
        _ = sum
            (array.getOr (lowCell half butterfly) Mod.zero)
            (array.getOr (lowCell half butterfly + half) Mod.zero)
            butterfly := lowWritten
        _ = array.getOr cell Mod.zero
            + array.getOr (cell + half) Mod.zero
              * (rootPowers root values.size).getOr (cell % (2 * half) * count) Mod.one :=
          rewrite lowIs, remainder, strideIs),
    (second =>
      let small: offset - half < half := arithmetic [Nat.modLess cell (2 * half) wide]
      let (low, remainder) := splitButterfly half block (offset - half) positive small
      let highIs: lowCell half (offset - half + block * half) + half = cell := arithmetic [low, whole]
      let lowIs: lowCell half (offset - half + block * half) = cell - half := arithmetic [highIs]
      let inRange: offset - half + block * half < 0 + values.size / 2 :=
        arithmetic [halfSizeIs, blockRoom, blockSpread, total]
      let (_, highWritten) := written (offset - half + block * half) arithmetic inRange
      let butterfly := offset - half + block * half
      calc (transform.butterflies root values half array).getOr cell Mod.zero
        _ = ((List.rangeFrom (values.size / 2) 0).foldLeft array (butterflyStep root values half)).getOr
            (lowCell half butterfly + half)
            Mod.zero := rewrite folded, highIs
        _ = difference
            (array.getOr (lowCell half butterfly) Mod.zero)
            (array.getOr (lowCell half butterfly + half) Mod.zero)
            butterfly := highWritten
        _ = array.getOr (cell - half) Mod.zero
            - array.getOr cell Mod.zero
              * (rootPowers root values.size).getOr ((cell % (2 * half) - half) * count) Mod.one :=
          rewrite highIs, lowIs, remainder, strideIs)
  )
