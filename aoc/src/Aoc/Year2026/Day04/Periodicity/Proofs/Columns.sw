namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Proofs.Stripe (anyPaint)
import Aoc.Year2026.Day04.Spec (..)
import Std (Bool, DecEq, Eq, List, Nat, NonEmptyList, Option)

--| Every multiple of `period` is a good shift.
def GoodMultiples (barcode: Barcode) (period: Nat): Prop :=
  ∀ (shift ∈ List.stepRange period barcode.length period) => GoodShift barcode shift

def Stripe.isSeen: Stripe → Bool
  | Seen _ => True
  | Unreadable => False

--| The colour of the first readable stripe in `column`, or red if none is.
def columnColor (barcode: Barcode) (period column: Nat): Color :=
  match (0 ..< barcode.length).find (index => index % period == column && (barcode.getOr index Unreadable).isSeen) with
    | Some index => anyPaint (barcode.getOr index Unreadable)
    | None => Red

theorem sameColumnShift ∀ (start shift period: Nat)
    (positive: 0 < period)
    (same: (start + shift) % period = start % period):
    shift % period = 0 :=
  let nonzero: period ≠ 0 := zero => arithmetic
  let rest := shift % period
  let column := start % period
  let restBelow: rest < period := Nat.modLess shift period nonzero
  let columnBelow: column < period := Nat.modLess start period nonzero
  let wrapped: (column + rest) % period = column := calc (column + rest) % period
    _ = (start + rest) % period := Nat.modAddMod start rest period
    _ = (start + shift) % period := Nat.addModMod start shift period
    _ = column := same
  if fits: column + rest < period then
    let small := Nat.modSmall (column + rest) period fits
    arithmetic
  else
    let over := Nat.subModSelf (column + rest) period arithmetic
    let small := Nat.modSmall (column + rest - period) period arithmetic
    arithmetic

--| Two readable stripes in the same column, `shift` apart, have the same colour.
theorem agreeAhead ∀ (barcode: Barcode) (period: Nat)
    (positive: 0 < period)
    (good: GoodMultiples barcode period)
    (start shift: Nat) (first second: Color)
    (atStart: barcode.get start = Some (Seen first))
    (atShifted: barcode.get (start + shift) = Some (Seen second))
    (sameColumn: (start + shift) % period = start % period):
    first = second :=
  if none: shift = 0 then
    let both: Some (Seen first) = Some (Seen second) :=
      Eq.trans atStart.flipped (rewrite none at atShifted then atShifted)
    Eq.cong anyPaint (Option.someInjective both)
  else
    let multiple := sameColumnShift start shift period positive sameColumn
    let low: period ≤ shift :=
      if short: shift < period then
        let small := Nat.modSmall shift period short
        arithmetic
      else arithmetic
    let high: shift < barcode.length :=
      let below := NonEmptyList.getSomeLt barcode (start + shift) (Seen second) atShifted
      arithmetic
    let stepped: (shift - period) % period = 0 := rewrite Nat.subModSelf shift period low then multiple
    let member := (List.memStepRange shift period barcode.length period).backward ((low, high), stepped)
    DecEq.sound (good shift member start (Seen first) (Seen second) atStart atShifted)

theorem agreeInColumn ∀ (barcode: Barcode) (period: Nat)
    (positive: 0 < period)
    (good: GoodMultiples barcode period)
    (first second: Nat) (firstColor secondColor: Color)
    (atFirst: barcode.get first = Some (Seen firstColor))
    (atSecond: barcode.get second = Some (Seen secondColor))
    (sameColumn: first % period = second % period):
    firstColor = secondColor :=
  if ordered: first ≤ second then
    let ahead: first + (second - first) = second := arithmetic
    agreeAhead barcode period positive good first
      (second - first)
      firstColor
      secondColor
      atFirst
      (rewrite ahead then atSecond)
      (rewrite ahead then sameColumn.flipped)
  else
    let ahead: second + (first - second) = first := arithmetic
    (agreeAhead barcode period positive good second
      (first - second)
      secondColor
      firstColor
      atSecond
      (rewrite ahead then atFirst)
      (rewrite ahead then sameColumn)).flipped

theorem columnColorIs ∀ (barcode: Barcode) (period: Nat)
    (positive: 0 < period)
    (good: GoodMultiples barcode period)
    (index: Nat) (color: Color)
    (found: barcode.get index = Some (Seen color)):
    columnColor barcode period (index % period) = color :=
  let column := index % period
  let wanted := (other: Nat) => other % period == column && (barcode.getOr other Unreadable).isSeen
  let atIndex: barcode.getOr index Unreadable = Seen color :=
    NonEmptyList.getOrOfGet barcode index Unreadable (Seen color) found
  let below := NonEmptyList.getSomeLt barcode index (Seen color) found
  let member: index ∈ (0 ..< barcode.length) := (List.memRange index 0 barcode.length).backward (arithmetic, below)
  let passes: wanted index = True := rewrite atIndex, DecEq.refl column
  match chosen: (0 ..< barcode.length).find wanted with
    | None => (List.findNoneNotMem (0 ..< barcode.length) wanted index passes member chosen).impossible
    | Some other =>
      let (otherPasses, otherMember) := List.findSome (0 ..< barcode.length) wanted other chosen
      let (sameColumn, otherSeen) := Bool.andElim (other % period == column) _ otherPasses
      let (otherLow, otherBelow) := (List.memRange other 0 barcode.length).forward otherMember
      match otherStripe: barcode.getOr other Unreadable with
        | Seen otherColor =>
          let otherAt: barcode.get other = Some (Seen otherColor) :=
            rewrite <- otherStripe then NonEmptyList.getOfGetOr barcode other Unreadable otherBelow
          agreeInColumn barcode period positive good other index otherColor color otherAt found (DecEq.sound sameColumn)

--| Every multiple of a length is a good shift exactly when that many instructions could print the
--| barcode. One way, the stripes a multiple apart share an instruction, so they agree with its
--| colour and so with each other. The other way, each column's readable stripes all agree with
--| each other, so painting each column the colour of its first readable stripe prints them all.
theorem goodMultiplesIff ∀ (barcode: Barcode) (period: Nat)
    (positive: 0 < period):
    GoodMultiples barcode period
      ↔ ∃ (instructions: List Color) => instructions.length = period ∧ CouldPrint instructions barcode :=
  {
    forward = good =>
      let paint := columnColor barcode period
      let instructions := (0 ..< period).map paint
      let sized: instructions.length = period :=
        rewrite List.lengthMap (0 ..< period) paint, List.lengthRange 0 period then arithmetic
      (
        instructions,
        sized,
        index stripe found =>
          let column := index % period
          let below: column < period := Nat.modLess index period (zero => arithmetic)
          let painted: instructions.get column = Some (paint column) :=
            rewrite List.getOfGetOr instructions column Red (rewrite sized then below),
                List.getOrMapRange paint Red period 0 column below
          let shows: stripe = Seen (paint column) ∨ stripe = Unreadable := match same: stripe with
            | Unreadable => Inr byComputing
            | Seen color => Inl (Eq.cong Seen (columnColorIs barcode period positive good index color found).flipped)
          (paint column, rewrite sized then painted, shows)
      ),
    backward = (instructions, sized, could) =>
      shift member index first second atFirst atSecond =>
        let ((low, high), stepped) := (List.memStepRange shift period barcode.length period).forward member
        let multiple: shift % period = 0 := rewrite <- Nat.subModSelf shift period low then stepped
        let sameColumn: (index + shift) % instructions.length = index % instructions.length :=
          rewrite sized then Nat.modAddOfModZero index shift period multiple
        let (paintedFirst, gotFirst, showsFirst) := could index first atFirst
        let (paintedSecond, gotSecond, showsSecond) := could (index + shift) second atSecond
        let same: paintedFirst = paintedSecond :=
          Option.someInjective (Eq.trans gotFirst.flipped (rewrite sameColumn at gotSecond then gotSecond))
        match showsFirst, showsSecond with
          | Inl seenFirst, Inl seenSecond => rewrite seenFirst, seenSecond, same then DecEq.refl paintedSecond
          | Inl seenFirst, Inr unreadable => rewrite seenFirst, unreadable
          | Inr unreadable, _ => rewrite unreadable
  }
