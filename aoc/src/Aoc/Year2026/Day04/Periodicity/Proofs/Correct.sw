--| The literature's solver is right, given the counts its transforms compute: with each shift's
--| true mismatch count (`trueMismatches`), `shortestPeriod` finds the scan's answer
--| ([`shortestPeriodAgrees`]), and so the fewest instructions ([`shortestPeriodCorrect`]). A
--| length passes both searches' tests together: every multiple of it is a good shift (Columns.sw)
--| exactly when that many instructions could print the barcode, and a shift has no mismatches
--| exactly when it is good (Mismatches.sw).
--|
--| Not proved yet: that `mismatches` returns `trueMismatches`. That is the transform's
--| correctness, with [`valueBelow`] for reading the counts back from their residues, and it waits
--| for `mismatches` to be total.

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Periodicity (periodFits, shortestPeriod, stripeCode)
import Aoc.Year2026.Day04.Proofs (fewestCorrect, printableIff)
import Aoc.Year2026.Day04.Spec (IsFewest)
import Std (Array, Bool, DecEq, Eq, List, Mod, Nat, Option)

--| Each shift's mismatch count, from the definition.
def trueMismatches (barcode: Barcode): List Nat := (0 ..< barcode.length).map (mismatchCount (barcode.map stripeCode))

def goodShifts (barcode: Barcode): Array Bool := Array.fromList ((trueMismatches barcode).map (count => count == 0))

theorem findCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (same: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    xs.find p1 = xs.find p2 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite same x (Inl byComputing), findCongMem rest p1 p2 (y m => same y (Inr m))

theorem goodShiftAt ∀ (barcode: Barcode) (shift: Nat)
    (below: shift < barcode.length):
    (goodShifts barcode).getOr shift False = True ↔ GoodShift barcode shift :=
  let codes := barcode.map stripeCode
  let counts := trueMismatches barcode
  let isZero := (count: Nat) => count == 0
  let lengths: counts.length = barcode.length :=
    rewrite List.lengthMap (0 ..< barcode.length) (mismatchCount codes), List.lengthRange 0 barcode.length then
      arithmetic
  let read: (goodShifts barcode).getOr shift False = (mismatchCount codes shift == 0) := calc (goodShifts barcode).getOr
      shift False
    _ = (counts.map isZero).getOr shift False := byComputing
    _ = isZero (counts.getOr shift 0) := List.getOrMapLt counts shift 0 False (rewrite lengths then below) isZero
    _ = (mismatchCount codes shift == 0) :=
      rewrite List.getOrMapRange (mismatchCount codes) 0 barcode.length 0 shift below
  let free := mismatchFreeIff barcode shift
  rewrite read then
    {
      forward = zero => free.forward (DecEq.sound zero),
      backward = good => rewrite free.backward good then DecEq.refl 0
    }

theorem periodFitsIff ∀ (barcode: Barcode) (period: Nat):
    periodFits barcode.length (goodShifts barcode) period = True ↔ GoodMultiples barcode period :=
  let shifts := List.stepRange period barcode.length period
  let all := List.allReads shifts (shift => (goodShifts barcode).getOr shift False)
  let below := (shift: Nat) (member: shift ∈ shifts) =>
    let ((_, high), _) := (List.memStepRange shift period barcode.length period).forward member
    high
  {
    forward = fits =>
      shift member => (goodShiftAt barcode shift (below shift member)).forward (all.forward fits shift member),
    backward = good =>
      all.backward (shift member => (goodShiftAt barcode shift (below shift member)).backward (good shift member))
  }

theorem periodFitsAgrees ∀ (barcode: Barcode) (period: Nat)
    (positive: 0 < period):
    periodFits barcode.length (goodShifts barcode) period = printableIn (barcode.map .requirement) period :=
  let fits := periodFitsIff barcode period
  let multiples := goodMultiplesIff barcode period positive
  let printable := printableIff barcode period positive
  Bool.eqOfIff _ _ {
    forward = holds => printable.backward (multiples.forward (fits.forward holds)),
    backward = holds => fits.backward (multiples.backward (printable.forward holds))
  }

--| Given each shift's true mismatch count, the literature's search finds the scan's answer.
theorem shortestPeriodAgrees ∀ (barcode: Barcode):
    shortestPeriod barcode.length (trueMismatches barcode) = barcode.fewestInstructions :=
  Eq.cong
    (found => Option.getOrElse found 0)
    (findCongMem
      (1 ..= barcode.length)
      (periodFits barcode.length (goodShifts barcode))
      (printableIn (barcode.map .requirement))
      (period member =>
        let (low, _) := (List.memRange period 1 (barcode.length + 1)).forward member
        periodFitsAgrees barcode period arithmetic))

theorem shortestPeriodCorrect ∀ (barcode: Barcode):
    IsFewest barcode (shortestPeriod barcode.length (trueMismatches barcode)) :=
  rewrite shortestPeriodAgrees barcode then fewestCorrect barcode

--| A count below the modulus comes back from its residue unchanged.
theorem valueBelow ∀ [n: Nat] (count: Nat) (below: count < n): (Mod.ofNat count: Mod n).value = count := match n with
  | Succ size => rewrite Mod.valueOfNat count then Nat.modSmall count (Succ size) below
