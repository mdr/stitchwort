-- N! (default 400000) by a product tree, so that the large multiplications are
-- between numbers of like size, then the sum of its decimal digits, taken by
-- splitting the number at powers of ten until the parts are small enough to
-- print. The argument is N.
import Std (Fail, IO, List, Nat, Text)

--| The product of the `count` numbers from `low`.
def product (low count: Nat): Nat
    decreasing count
:=
  if count == 0 then 1
  else if count == 1 then low
  else
    let half := count / 2
    product low half * product (low + half) (count - half) [decreasing := arithmetic]

--| `place` and its repeated squares up to `n`, largest first, put in front of
--| `found`.
def splitPoints (n place: Nat) (found: List Nat): {Partial} List Nat :=
  if n < place then found else splitPoints n (place * place) [place, ..found]

--| The sum of the decimal digits of `n`, which is below the square of the first
--| split point, or has at most 18 digits when there are none left.
def digitSum: List Nat → Nat → Nat
  | [], n => n.toText.fold 0 (digit sum => sum + digit.digitValue.getOrElse 0)
  | [place, ..smaller], n => digitSum smaller (n / place) + digitSum smaller (n % place)

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [] => 400000
    | [text] => Fail.need text.toNat "expected no arguments, or a number"
    | _ => Fail.fail "expected no arguments, or a number"
  let factorial := product 1 n
  IO.print "${digitSum (splitPoints factorial 1000000000000000000 []) factorial}"
