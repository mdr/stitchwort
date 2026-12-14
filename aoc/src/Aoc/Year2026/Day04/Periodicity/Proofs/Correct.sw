--| The literature's solver is right, given the counts its transforms compute: with each shift's
--| true mismatch count (`trueMismatches`), `shortestPeriod` finds the scan's answer
--| ([`shortestPeriodAgrees`]), and so the fewest instructions ([`shortestPeriodCorrect`]). A
--| length passes both searches' tests together: every multiple of it is a good shift (Columns.sw)
--| exactly when that many instructions could print the barcode, and a shift has no mismatches
--| exactly when it is good (Mismatches.sw). That `mismatches` returns `trueMismatches` is
--| [`mismatchesTrue`] (Solver.sw).

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Periodicity (fewestInstructions, mismatches, stripeCode)
import Aoc.Year2026.Day04.Proofs (fewestCorrect, printableIff)
import Aoc.Year2026.Day04.Spec (IsFewest)
import Std (Array, Bool, DecEq, Eq, List, Mod, Nat, Option)

--| `fewestInstructions` as a search over each shift's mismatch count.
def shortestPeriod (fewestPossible length: Nat) (mismatchCounts: List Nat): Nat :=
  let goodShift := mismatchCounts.map (count => count == 0) |> Array.fromList
  (fewestPossible ..< length).find (periodFits length goodShift) |> .getOrElse length

def periodFits (length: Nat) (goodShift: Array Bool) (period: Nat): Bool :=
  List.stepRange period length period |> .all (shift => goodShift.getOr shift False)

theorem fewestInstructionsSearch ∀ (barcode: Barcode):
    fewestInstructions barcode
      = shortestPeriod barcode.fewestPossible barcode.length (mismatches (barcode.map stripeCode)) :=
  byComputing

--| Each shift's mismatch count, from the definition.
def trueMismatches (barcode: Barcode): List Nat := (0 ..< barcode.length).map (mismatchCount (barcode.map stripeCode))

def goodShifts (barcode: Barcode): Array Bool := Array.fromList ((trueMismatches barcode).map (count => count == 0))

theorem goodShiftAt ∀ (barcode: Barcode) (shift: Nat)
    (below: shift < barcode.length):
    (goodShifts barcode).getOr shift False = True ↔ GoodShift barcode shift :=
  let codes := barcode.map stripeCode
  let counts := trueMismatches barcode
  let isZero := (count: Nat) => count == 0
  let lengths: counts.length = barcode.length :=
    rewrite List.lengthMap (0 ..< barcode.length) (mismatchCount codes), List.lengthRange 0 barcode.length then
      arithmetic
  let read: (goodShifts barcode).getOr shift False = (mismatchCount codes shift == 0) :=
    calc (goodShifts barcode).getOr shift False
      _ = (counts.map isZero).getOr shift False := byComputing
      _ = isZero (counts.getOr shift 0) := List.getOrMapLt counts shift 0 False (arithmetic) isZero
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
    shortestPeriod barcode.fewestPossible barcode.length (trueMismatches barcode) = barcode.fewestInstructions :=
  Eq.cong
    (found => Option.getOrElse found barcode.length)
    (List.findCongMem
      (barcode.fewestPossible ..< barcode.length)
      (periodFits barcode.length (goodShifts barcode))
      (printableIn (barcode.map .requirement))
      (period member =>
        let (low, _) := (List.memRange period barcode.fewestPossible barcode.length).forward member
        periodFitsAgrees barcode period (arithmetic [Nat.leMaxLeft 1 barcode.colors.length])))

theorem shortestPeriodCorrect ∀ (barcode: Barcode):
    IsFewest barcode (shortestPeriod barcode.fewestPossible barcode.length (trueMismatches barcode)) :=
  rewrite shortestPeriodAgrees barcode then fewestCorrect barcode

--| A count below the modulus comes back from its residue unchanged.
theorem valueBelow ∀ [n: Nat] (count: Nat) (below: count < n): (Mod.ofNat count: Mod n).value = count := match n with
  | Succ size => rewrite Mod.valueOfNat count then Nat.modSmall count (Succ size) below
