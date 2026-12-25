-- expect-error: E-REFL
-- expect-warning: W-MATCH-NOT-FOUND
-- A `match` on a call the goal hasn't got, and hasn't got anything close to
-- either: the goal's call of `look` has other rows and another number. The
-- error says nothing of that call.
import Std (Nat, Option, List)

--| The first of `rows` that is `n`, looked for from one end or the other.
def look (rows: List Nat) (fromLeft: Bool) (n: Nat): Option Nat :=
  if fromLeft then rows.find (row => row == n) else rows.reverse.find (row => row == n)

def count (rows: List Nat) (n: Nat): Nat := match look rows False n with
  | None => 0
  | Some _ => 1

theorem countIsZero ∀ (rows others: List Nat) (n m: Nat): count rows n = 0 := match unrelated: look others False m with
  | None => byComputing
  | Some _ => byComputing
