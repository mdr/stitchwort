--| Every shift's mismatch count is at most `192` per stripe ([`mismatchCountAtMost`]): codes run
--| from 0 to 6, and `a * b * (a - b)^2` is largest, 192, at 6 and 2. So the counts fit below the
--| transform's modulus, which is above `192 * length`.

namespace Aoc.Year2026.Day04.Periodicity.Proofs
import Aoc.Year2026.Day04 (..)
import Aoc.Year2026.Day04.Periodicity (stripeCode)
import Std (Finite, List, Nat, NonEmptyList)

theorem termAtMost ∀ (first second: Stripe): mismatchTerm (stripeCode first) (stripeCode second) ≤ 192 :=
  let pair := (first, second)
  Finite.check (((first, second)) => Nat.leq (mismatchTerm (stripeCode first) (stripeCode second)) 192) byComputing pair

--| Past the end, a code reads as an unreadable stripe's.
theorem codeAt ∀ (barcode: Barcode) (index: Nat):
    (barcode.map stripeCode).getOr index 0 = stripeCode (barcode.getOr index Unreadable) :=
  NonEmptyList.getOrMap barcode index Unreadable stripeCode

theorem mismatchCountAtMost ∀ (barcode: Barcode) (shift: Nat):
    mismatchCount (barcode.map stripeCode) shift ≤ 192 * barcode.length :=
  let codes := barcode.map stripeCode
  let each :=
    List.sumByTimesAtMost
      (0 ..< codes.length - shift)
      (index => mismatchTerm (codes.getOr index 0) (codes.getOr (index + shift) 0))
      192
      (index =>
        rewrite codeAt barcode index, codeAt barcode (index + shift) then
          termAtMost (barcode.getOr index Unreadable) (barcode.getOr (index + shift) Unreadable))
  let lengths: codes.length = barcode.length := NonEmptyList.lengthMap barcode stripeCode
  arithmetic [each, List.lengthRange 0 (codes.length - shift), lengths]
