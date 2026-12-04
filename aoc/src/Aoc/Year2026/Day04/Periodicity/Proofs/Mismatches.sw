namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Periodicity (stripeCode)
import Std (DecEq, Finite, List, Nat, NonEmptyList, Option)

--| Two stripes could have been painted by the same instruction.
def Stripe.agrees: Stripe → Stripe → Bool
  | Unreadable, _ => True
  | _, Unreadable => True
  | Seen first, Seen second => first == second

--| Laid over itself `shift` stripes along, the barcode has no clash.
def GoodShift (barcode: Barcode) (shift: Nat): Prop :=
  ∀ (index: Nat) (first second: Stripe) => barcode.get index = Some first
    → barcode.get (index + shift) = Some second
    → first.agrees second = True

def gap (a b: Nat): Nat := if a ≤ b then b - a else a - b

--| Clifford and Clifford's term, `a * b * (a - b)^2` over the integers.
def mismatchTerm (a b: Nat): Nat := a * b * gap a b * gap a b

--| What the transforms compute for `shift`: the terms for every pair of codes `shift` apart.
def mismatchCount (codes: NonEmptyList Nat) (shift: Nat): Nat :=
  (0 ..< codes.length - shift).sumBy (index => mismatchTerm (codes.getOr index 0) (codes.getOr (index + shift) 0))

theorem termZeroAgrees ∀ (first second: Stripe):
    (mismatchTerm (stripeCode first) (stripeCode second) == 0) = first.agrees second :=
  DecEq.sound
    (Finite.check
      (((first, second)) => (mismatchTerm (stripeCode first) (stripeCode second) == 0) == first.agrees second)
      byComputing
      (first, second))

--| A shift has no mismatches exactly when it is good: every term is a natural number, so the sum
--| is zero exactly when every term is, and a term is zero exactly when its two stripes agree.
theorem mismatchFreeIff ∀ (barcode: Barcode) (shift: Nat):
    mismatchCount (barcode.map stripeCode) shift = 0 ↔ GoodShift barcode shift :=
  let codes := barcode.map stripeCode
  let lengths: codes.length = barcode.length := NonEmptyList.lengthMap barcode stripeCode
  let codeAt: ∀ (index: Nat) => codes.getOr index 0 = stripeCode (barcode.getOr index Unreadable) := index =>
    NonEmptyList.getOrMap barcode index Unreadable stripeCode
  let term := (index: Nat) => mismatchTerm (codes.getOr index 0) (codes.getOr (index + shift) 0)
  {
    forward = zero =>
      index first second atFirst atSecond =>
        let below: index + shift < barcode.length := NonEmptyList.getSomeLt barcode (index + shift) second atSecond
        let member: index ∈ (0 ..< codes.length - shift) :=
          (List.memRange index 0 (codes.length - shift)).backward (arithmetic, arithmetic)
        let termZero := List.sumByZeroElim (0 ..< codes.length - shift) term zero index member
        let firstIs := NonEmptyList.getOrOfGet barcode index Unreadable first atFirst
        let secondIs := NonEmptyList.getOrOfGet barcode (index + shift) Unreadable second atSecond
        let same: mismatchTerm (stripeCode first) (stripeCode second) = 0 :=
          rewrite <- firstIs, <- secondIs, <- codeAt index, <- codeAt (index + shift) then termZero
        (rewrite <- termZeroAgrees first second, same),
    backward = good =>
      List.sumByZeroIntro (0 ..< codes.length - shift) term (index member =>
        let (low, high) := (List.memRange index 0 (codes.length - shift)).forward member
        let atFirst := NonEmptyList.getOfGetOr barcode index Unreadable arithmetic
        let atSecond := NonEmptyList.getOfGetOr barcode (index + shift) Unreadable arithmetic
        let agrees := good index _ _ atFirst atSecond
        let zero :=
          rewrite <- termZeroAgrees
                (barcode.getOr index Unreadable)
                (barcode.getOr (index + shift) Unreadable) at agrees then
            agrees
        rewrite codeAt index, codeAt (index + shift) then DecEq.sound zero)
  }
