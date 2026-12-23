-- N! (default 400000) by a product tree, so that the large multiplications are
-- between numbers of like size, then the sum of its decimal digits. The
-- argument is N.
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

def digitSum (n: Nat): Nat := n.toText.fold 0 (digit sum => sum + digit.digitValue.getOrElse 0)

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [] => 400000
    | [text] => Fail.need text.toNat "expected no arguments, or a number"
    | _ => Fail.fail "expected no arguments, or a number"
  IO.print "${digitSum (product 1 n)}"
