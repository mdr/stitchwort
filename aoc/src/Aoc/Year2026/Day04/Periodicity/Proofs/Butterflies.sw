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
    ((List.rangeFrom count start).foldLeft table (entries _ =>
      entries.push (entries.getOr (entries.size - 1) Mod.one * root))).size
      = start + count
      ∧ (∀ (index: Nat) => index < start + count
        → ((List.rangeFrom count start).foldLeft table (entries _ =>
              entries.push (entries.getOr (entries.size - 1) Mod.one * root))).getOr index Mod.one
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
  (1 ..< size / 2).foldLeft (Array.fromList [Mod.one]) (entries _ =>
    entries.push (entries.getOr (entries.size - 1) Mod.one * root))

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

--| The transform of `span` of the values: from `start`, every `values.size / span`th one, at the
--| root's `values.size / span`th power, whose order is `span`.
def blockDft [n: Nat] (root: Mod n) (values: Array (Mod n)) (span start point: Nat): Mod n :=
  let step := values.size / span
  (0 ..< span).sumBy (k => values.getOr (k * step + start) Mod.zero * Mod.pow root (step * (k * point)))

--| After `level` levels: cell `t` of block `c`, `2^level` wide, holds the transform of that span
--| of the values starting at `c`'s bits reversed, at point `t`.
def LevelHolds [n: Nat] (root: Mod n) (values: Array (Mod n)) (width level: Nat) (array: Array (Mod n)): Prop :=
  array.size = values.size
    ∧ (∀ (cell: Nat) => cell < values.size
      → array.getOr cell Mod.zero
        = blockDft root values
          (Nat.pow 2 level)
          (Nat.reverseBits (width - level) (cell / Nat.pow 2 level))
          (cell % Nat.pow 2 level))

theorem log2Pow ∀ (k: Nat): Nat.log2 (Nat.pow 2 k) = k :=
  let atLeast := Nat.leLog2OfPowLe k (Nat.pow 2 k) arithmetic
  let below: Nat.pow 2 k < Nat.pow 2 (k + 1) := arithmetic [Nat.powSuccPos 1 k]
  let atMost := Nat.bitLengthLeOfLt (Nat.pow 2 k) (k + 1) below
  (arithmetic [atLeast, atMost]: Nat.bitLength (Nat.pow 2 k) - 1 = k)

theorem transformFold ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)):
    transform root values
      = (List.rangeFrom (Nat.log2 values.size) 0).foldLeft
        (Array.tabulate values.size (index => values.getOr (Nat.reverseBits (Nat.log2 values.size) index) Mod.zero))
        (array level => transform.butterflies root values (Nat.pow 2 level) array) :=
  byComputing

--| Before any level, each cell holds its bit-reversed value: a transform of one point.
theorem initialHolds ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (width: Nat):
    LevelHolds root values width 0
      (Array.tabulate values.size (index => values.getOr (Nat.reverseBits width index) Mod.zero)) :=
  let reordered := Array.tabulate values.size (index => values.getOr (Nat.reverseBits width index) Mod.zero)
  let cells := (cell: Nat) (below: cell < values.size) =>
    let start := Nat.reverseBits width cell
    let step := values.size / Nat.pow 2 0
    let term := (k: Nat) => values.getOr (k * step + start) Mod.zero * Mod.pow root (step * (k * 0))
    let single := List.sumByRangeSingle term 0 (Nat.pow 2 0) 0 arithmetic arithmetic (j low high other =>
      (other arithmetic).impossible)
    let first: 0 * step + start = start := arithmetic
    let none: step * (0 * 0) = 0 := arithmetic
    let quotient: cell / Nat.pow 2 0 = cell := arithmetic
    let remainder: cell % Nat.pow 2 0 = 0 := arithmetic
    let widthSame: width - 0 = width := arithmetic
    let point: blockDft root values (Nat.pow 2 0) start 0 = values.getOr start Mod.zero :=
      calc blockDft root values (Nat.pow 2 0) start 0
        _ = term 0 := single
        _ = values.getOr start Mod.zero :=
          rewrite first, none, Mod.powZero root, Mod.mulOne (values.getOr start Mod.zero)
    (rewrite Array.getOrTabulate values.size
          (index => values.getOr (Nat.reverseBits width index) Mod.zero)
          cell
          Mod.zero
          below,
        quotient,
        remainder,
        widthSame then
      point.flipped: reordered.getOr cell Mod.zero
      = blockDft root values (Nat.pow 2 0) (Nat.reverseBits (width - 0) (cell / Nat.pow 2 0)) (cell % Nat.pow 2 0))
  (Array.sizeTabulate values.size _, cells)

--| One level of butterflies merges pairs of blocks.
theorem levelStep ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (width level: Nat)
    (array: Array (Mod n))
    (sizeIs: values.size = Nat.pow 2 width)
    (halfTurn: HalfTurn root values.size)
    (early: level < width)
    (holds: LevelHolds root values width level array):
    LevelHolds root values width (level + 1) (transform.butterflies root values (Nat.pow 2 level) array) :=
  let rest := width - level - 1
  let half := Nat.pow 2 level
  let count := Nat.pow 2 rest
  let positive: 0 < half := Nat.powSuccPos 1 level
  let countPositive: 0 < count := Nat.powSuccPos 1 rest
  let widthSplit: width = rest + level + 1 := arithmetic
  let shape: values.size = 2 * half * count := calc values.size
    _ = Nat.pow 2 width := sizeIs
    _ = Nat.pow 2 (rest + level + 1) := Eq.cong (exponent => Nat.pow 2 exponent) widthSplit
    _ = Nat.pow 2 (rest + level) * Nat.pow 2 1 := Nat.powAdd 2 (rest + level) 1
    _ = count * half * Nat.pow 2 1 := rewrite Nat.powAdd 2 rest level
    _ = 2 * half * count := algebra
  let halfSize: values.size / 2 = half * count :=
    let regroup: 2 * half * count = 0 + half * count * 2 := algebra
    rewrite shape, regroup, Nat.divAddMul 0 (half * count) 2
  let narrowSize: values.size / half = 2 * count :=
    let regroup: 2 * half * count = 0 + 2 * count * half := algebra
    let ok: half ≠ 0 := zero => arithmetic
    rewrite shape, regroup, Nat.divAddMul 0 (2 * count) half
  let narrow: half * (values.size / half) = values.size := rewrite narrowSize, shape then algebra
  let negHalf: Mod.pow root (values.size / 2) = -Mod.one := match halfTurn with
    | Inl one =>
      let big := Nat.leMulPos half count countPositive
      let noHalf := rewrite one at halfSize then halfSize
      (arithmetic [noHalf, big, positive]: Void).impossible
    | Inr turn => turn
  let fullTurn: Mod.pow root values.size = Mod.one :=
    let doubled: Mod.pow root (values.size / 2 * 2) = Mod.one :=
      rewrite Mod.powMul root (values.size / 2) 2, negHalf then Mod.negOnePowEven 1
    let double: values.size / 2 * 2 = values.size := rewrite halfSize, shape then algebra
    rewrite double at doubled then doubled
  let widthHere: width - level = rest + 1 := arithmetic
  let widthNext: width - (level + 1) = rest := arithmetic
  let spanNext: Nat.pow 2 (level + 1) = 2 * half := Nat.powSucc 2 level
  (
    Eq.trans (butterfliesSize root values half array) holds.left,
    (cell below =>
      let whole: cell = cell % (2 * half) + cell / (2 * half) * (2 * half) := arithmetic [Nat.divModEq cell (2 * half)]
      let small := Nat.modLess cell (2 * half) (zero => arithmetic)
      rewrite spanNext, widthNext then
        levelCell root values width level rest array widthHere shape halfSize narrow negHalf fullTurn holds cell
          (cell / (2 * half))
          (cell % (2 * half))
          whole
          small
          below)
  )

theorem levelsHold ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (width count level: Nat)
    (array: Array (Mod n))
    (sizeIs: values.size = Nat.pow 2 width)
    (halfTurn: HalfTurn root values.size)
    (within: level + count ≤ width)
    (holds: LevelHolds root values width level array):
    LevelHolds root values width
      (level + count)
      ((List.rangeFrom count level).foldLeft array (array level =>
        transform.butterflies root values (Nat.pow 2 level) array)) :=
  match count with
    | Zero => holds
    | Succ rest =>
      let next := levelStep root values width level array sizeIs halfTurn arithmetic holds
      let later := levelsHold root values width rest (level + 1) _ sizeIs halfTurn arithmetic next
      rewrite <- (arithmetic: level + 1 + rest = level + Succ rest) then later

--| After every level, the one block is the whole transform.
theorem finalIsDft ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (width: Nat)
    (array: Array (Mod n))
    (sizeIs: values.size = Nat.pow 2 width)
    (holds: LevelHolds root values width width array) (point: Nat)
    (below: point < values.size):
    array.getOr point Mod.zero = dft root values point :=
  let positive: 0 < values.size := rewrite sizeIs then Nat.powSuccPos 1 width
  let ok: values.size ≠ 0 := zero => arithmetic [positive]
  let stepIs: values.size / values.size = 1 :=
    let divided := Nat.divAddMul 0 1 values.size
    let whole: 0 + 1 * values.size = values.size := arithmetic
    let wholeDivided := rewrite whole at divided then divided
    let none := Nat.divSmall 0 values.size positive
    arithmetic [wholeDivided, none]
  let widthGone: width - width = 0 := arithmetic
  let pointSame: point % Nat.pow 2 width = point := Nat.modSmall point (Nat.pow 2 width) (rewrite <- sizeIs then below)
  calc array.getOr point Mod.zero
    _ = blockDft root values (Nat.pow 2 width) 0 point := rewrite holds.right point below, widthGone, pointSame
    _ = dft root values point :=
      rewrite <- sizeIs then
        List.sumByCong _ _ _ (k =>
          let index: k * 1 + 0 = k := arithmetic
          let power: 1 * (k * point) = k * point := arithmetic
          rewrite stepIs, index, power)

--| `x * (p * q) = p * (x * q)`, for pulling a common factor out of a sum's terms.
theorem mulSwapLeft ∀ [n: Nat] (x p q: Mod n): x * (p * q) = p * (x * q) := calc x * (p * q)
  _ = x * p * q := (Mod.mulAssoc x p q).flipped
  _ = p * x * q := Eq.cong (front => front * q) (Mod.mulComm x p)
  _ = p * (x * q) := Mod.mulAssoc p x q

--| A block's transform repeats every `span` points, when the root's order divides the size.
theorem blockPeriodic ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (span start point: Nat)
    (whole: span * (values.size / span) = values.size)
    (turn: Mod.pow root values.size = Mod.one):
    blockDft root values span start (point + span) = blockDft root values span start point :=
  let step := values.size / span
  List.sumByCong _ _ _ (k =>
    let exponent: step * (k * (point + span)) = step * (k * point) + span * step * k := algebra
    let full: Mod.pow root (span * step * k) = Mod.one :=
      rewrite whole, Mod.powMul root values.size k, turn then Mod.onePow k
    let power: Mod.pow root (step * (k * (point + span))) = Mod.pow root (step * (k * point)) :=
      rewrite exponent, Mod.powAdd root (step * (k * point)) (span * step * k), full then
        Mod.mulOne (Mod.pow root (step * (k * point)))
    Eq.cong (twiddle => values.getOr (k * step + start) Mod.zero * twiddle) power)

--| A transform of `2 * half` points splits into its even points' transform and its odd points',
--| the odd ones turned by the root's `step * point`th power, where `step` is the wider span's
--| step through the values.
theorem mergeHalves ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half step start point: Nat)
    (shape: values.size = 2 * half * step)
    (positive: 0 < half):
    blockDft root values (2 * half) start point
      = blockDft root values half start point
        + Mod.pow root (step * point) * blockDft root values half (start + step) point :=
  let wideStep: values.size / (2 * half) = step :=
    let regroup: 2 * half * step = 0 + step * (2 * half) := algebra
    let wide: 2 * half ≠ 0 := zero => arithmetic
    rewrite shape, regroup, Nat.divAddMul 0 step (2 * half)
  let narrowStep: values.size / half = 2 * step :=
    let regroup: 2 * half * step = 0 + 2 * step * half := algebra
    let ok: half ≠ 0 := zero => arithmetic
    rewrite shape, regroup, Nat.divAddMul 0 (2 * step) half
  let term := (k: Nat) => values.getOr (k * step + start) Mod.zero * Mod.pow root (step * (k * point))
  let narrowTerm := (from k: Nat) =>
    values.getOr (k * (2 * step) + from) Mod.zero * Mod.pow root (2 * step * (k * point))
  let evens := (j: Nat) =>
    let index: 2 * j * step + start = j * (2 * step) + start := algebra
    let exponent: step * (2 * j * point) = 2 * step * (j * point) := algebra
    (rewrite index, exponent: term (2 * j) = narrowTerm start j)
  let odds := (j: Nat) =>
    let index: (2 * j + 1) * step + start = j * (2 * step) + (start + step) := algebra
    let exponent: step * ((2 * j + 1) * point) = step * point + 2 * step * (j * point) := algebra
    (rewrite index, exponent, Mod.powAdd root (step * point) (2 * step * (j * point)) then mulSwapLeft _ _ _: term
      (2 * j + 1)
      = Mod.pow root (step * point) * narrowTerm (start + step) j)
  calc blockDft root values (2 * half) start point
    _ = (0 ..< 2 * half).sumBy term := rewrite wideStep
    _ = (0 ..< half).sumBy (j => term (2 * j)) + (0 ..< half).sumBy (j => term (2 * j + 1)) :=
      List.sumByRangeEvensOdds term half
    _ = (0 ..< half).sumBy (narrowTerm start)
        + (0 ..< half).sumBy (j => Mod.pow root (step * point) * narrowTerm (start + step) j) :=
      rewrite List.sumByCong _ _ _ evens, List.sumByCong _ _ _ odds
    _ = (0 ..< half).sumBy (narrowTerm start)
        + Mod.pow root (step * point) * (0 ..< half).sumBy (narrowTerm (start + step)) :=
      rewrite Mod.sumByMulLeft (0 ..< half) (Mod.pow root (step * point)) (narrowTerm (start + step))
    _ = blockDft root values half start point
        + Mod.pow root (step * point) * blockDft root values half (start + step) point := rewrite narrowStep

--| `remainder + quotient * divisor`, divided by `divisor`, for a remainder below it.
theorem divModOf ∀ (divisor quotient remainder: Nat)
    (small: remainder < divisor):
    (remainder + quotient * divisor) / divisor = quotient ∧ (remainder + quotient * divisor) % divisor = remainder :=
  let ok: divisor ≠ 0 := zero => arithmetic
  (
    rewrite Nat.divAddMul remainder quotient divisor, Nat.divSmall remainder divisor small then arithmetic,
    rewrite Nat.modAddMul remainder quotient divisor then Nat.modSmall remainder divisor small
  )

--| An even block's number, bits reversed, is its pair's; an odd one's is that plus the top bit.
theorem reverseEven ∀ (width block: Nat): Nat.reverseBits (width + 1) (2 * block) = Nat.reverseBits width block :=
  let (quotient, remainder) := divModOf 2 block 0 arithmetic
  let regroup: 2 * block = 0 + block * 2 := algebra
  rewrite Nat.reverseBitsSucc width (2 * block), regroup, remainder, quotient then arithmetic

theorem reverseOdd ∀ (width block: Nat):
    Nat.reverseBits (width + 1) (2 * block + 1) = Nat.pow 2 width + Nat.reverseBits width block :=
  let (quotient, remainder) := divModOf 2 block 1 arithmetic
  let regroup: 2 * block + 1 = 1 + block * 2 := algebra
  rewrite Nat.reverseBitsSucc width (2 * block + 1), regroup, remainder, quotient then arithmetic

theorem twiddleIs ∀ [n: Nat]
    (root: Mod n) (size index: Nat)
    (below: index < size / 2):
    (rootPowers root size).getOr index Mod.one = Mod.pow root index :=
  let first := (entry: Nat) (small: entry < 1) =>
    (rewrite (arithmetic: entry = 0), Mod.powZero root: (Array.fromList [Mod.one]).getOr entry Mod.one
      = Mod.pow root entry)
  let (_, holds) := powersTable root (size / 2 - 1) 1 (Array.fromList [Mod.one]) byComputing arithmetic first
  holds index arithmetic

theorem butterfliesSize ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (half: Nat)
    (array: Array (Mod n)):
    (transform.butterflies root values half array).size = array.size :=
  rewrite butterfliesFold root values half array then foldKeepsSize _ _ _ (stepKeeps root values half)

--| A butterfly's difference, with the half-turn -1 folded in.
theorem plusNegTurn ∀ [n: Nat] (even twiddle odd: Mod n): even + twiddle * -Mod.one * odd = even - odd * twiddle :=
  calc even + twiddle * -Mod.one * odd
    _ = even + -twiddle * odd := rewrite Mod.mulNeg twiddle Mod.one, Mod.mulOne twiddle
    _ = even + odd * -twiddle := rewrite Mod.mulComm (-twiddle) odd
    _ = even + -(odd * twiddle) := rewrite Mod.mulNeg odd twiddle
    _ = even - odd * twiddle := (Mod.subEq even (odd * twiddle)).flipped

--| [`levelStep`] for one cell, `offset` into block `block` of the next level's `2 * half`.
theorem levelCell ∀ [n: Nat]
    (root: Mod n)
    (values: Array (Mod n)) (width level rest: Nat)
    (array: Array (Mod n))
    (widthHere: width - level = rest + 1)
    (shape: values.size = 2 * Nat.pow 2 level * Nat.pow 2 rest)
    (halfSize: values.size / 2 = Nat.pow 2 level * Nat.pow 2 rest)
    (narrow: Nat.pow 2 level * (values.size / Nat.pow 2 level) = values.size)
    (negHalf: Mod.pow root (values.size / 2) = -Mod.one)
    (fullTurn: Mod.pow root values.size = Mod.one)
    (holds: LevelHolds root values width level array) (cell block offset: Nat)
    (cellIs: cell = offset + block * (2 * Nat.pow 2 level))
    (small: offset < 2 * Nat.pow 2 level)
    (below: cell < values.size):
    (transform.butterflies root values (Nat.pow 2 level) array).getOr cell Mod.zero
      = blockDft root values (2 * Nat.pow 2 level) (Nat.reverseBits rest block) offset :=
  let half := Nat.pow 2 level
  let count := Nat.pow 2 rest
  let positive: 0 < half := Nat.powSuccPos 1 level
  let countPositive: 0 < count := Nat.powSuccPos 1 rest
  let start := Nat.reverseBits rest block
  let offsetIs: cell % (2 * half) = offset := rewrite cellIs then (divModOf (2 * half) block offset small).right
  let blockIs: cell / (2 * half) = block := rewrite cellIs then (divModOf (2 * half) block offset small).left
  let blockBelowAsDivided := Nat.divLtOfLtMul cell (2 * half) count arithmetic [shape]
  let blockBelow: block < count := rewrite blockIs at blockBelowAsDivided then blockBelowAsDivided
  let room := Nat.leMulRight (block + 1) count (2 * half) arithmetic
  let spread: (block + 1) * (2 * half) = block * (2 * half) + 2 * half := algebra
  let total: count * (2 * half) = 2 * half * count := algebra
  let (lower, upper) := levelCells root values half count array positive shape holds.left cell below
  let twiddle := (point: Nat) (pointSmall: point < half) =>
    let twiddleRoom := Nat.leMulRight (point + 1) half count arithmetic
    let twiddleSpread: (point + 1) * count = point * count + count := algebra
    twiddleIs root values.size (point * count) arithmetic [halfSize, twiddleRoom, twiddleSpread, countPositive]
  if first: offset < half then
    let lowIs: cell = offset + 2 * block * half := rewrite cellIs then algebra
    let highIs: cell + half = offset + (2 * block + 1) * half := rewrite cellIs then algebra
    let (lowQuotient, lowRemainder) := divModOf half (2 * block) offset first
    let (highQuotient, highRemainder) := divModOf half (2 * block + 1) offset first
    let highBelow: cell + half < values.size := arithmetic [cellIs, room, spread, total, shape]
    calc (transform.butterflies root values half array).getOr cell Mod.zero
      _ = array.getOr cell Mod.zero
          + array.getOr (cell + half) Mod.zero
            * (rootPowers root values.size).getOr (cell % (2 * half) * count) Mod.one :=
        lower (rewrite offsetIs then first)
      _ = blockDft root values half start offset
          + blockDft root values half (count + start) offset * Mod.pow root (offset * count) :=
        rewrite holds.right cell below,
            holds.right (cell + half) highBelow,
            widthHere,
            offsetIs,
            twiddle offset first,
            highIs,
            highRemainder,
            highQuotient,
            lowIs,
            lowRemainder,
            lowQuotient,
            reverseEven rest block,
            reverseOdd rest block
      _ = blockDft root values half start offset
          + Mod.pow root (count * offset) * blockDft root values half (start + count) offset :=
        rewrite Nat.addComm count start,
            Nat.mulComm offset count,
            Mod.mulComm (blockDft root values half (start + count) offset) (Mod.pow root (count * offset))
      _ = blockDft root values (2 * half) start offset :=
        (mergeHalves root values half count start offset shape positive).flipped
  else
    let point := offset - half
    let pointSmall: point < half := arithmetic
    let doubled: block * (2 * half) = 2 * block * half := algebra
    let oddSpread: (2 * block + 1) * half = 2 * block * half + half := algebra
    let lowIs: cell - half = point + 2 * block * half := rewrite cellIs then arithmetic [doubled]
    let highIs: cell = point + (2 * block + 1) * half := rewrite cellIs then arithmetic [doubled, oddSpread]
    let (lowQuotient, lowRemainder) := divModOf half (2 * block) point pointSmall
    let (highQuotient, highRemainder) := divModOf half (2 * block + 1) point pointSmall
    let lowBelow: cell - half < values.size := arithmetic
    let offsetAgain: offset = point + half := arithmetic
    let turned: Mod.pow root (count * offset) = Mod.pow root (count * point) * -Mod.one :=
      let exponent: count * offset = count * point + half * count := calc count * offset
        _ = count * (point + half) := Eq.cong (factor => count * factor) offsetAgain
        _ = count * point + half * count := algebra
      rewrite exponent, Mod.powAdd root (count * point) (half * count), <- halfSize, negHalf
    calc (transform.butterflies root values half array).getOr cell Mod.zero
      _ = array.getOr (cell - half) Mod.zero
          - array.getOr cell Mod.zero
            * (rootPowers root values.size).getOr ((cell % (2 * half) - half) * count) Mod.one :=
        upper (rewrite offsetIs then arithmetic)
      _ = blockDft root values half start point
          - blockDft root values half (count + start) point * Mod.pow root (point * count) :=
        rewrite holds.right (cell - half) lowBelow,
            holds.right cell below,
            widthHere,
            offsetIs,
            twiddle point pointSmall,
            lowIs,
            lowRemainder,
            lowQuotient,
            highIs,
            highRemainder,
            highQuotient,
            reverseEven rest block,
            reverseOdd rest block
      _ = blockDft root values half start point
          + Mod.pow root (count * point) * -Mod.one * blockDft root values half (start + count) point :=
        rewrite Nat.addComm count start, Nat.mulComm point count then (plusNegTurn _ _ _).flipped
      _ = blockDft root values half start offset
          + Mod.pow root (count * offset) * blockDft root values half (start + count) offset :=
        rewrite offsetAgain,
            blockPeriodic root values half start point narrow fullTurn,
            blockPeriodic root values half (start + count) point narrow fullTurn,
            <- offsetAgain,
            turned
      _ = blockDft root values (2 * half) start offset :=
        (mergeHalves root values half count start offset shape positive).flipped
