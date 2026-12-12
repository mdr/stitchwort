-- expect-error: E-CASES
-- A hypothesis that waits for a list: the error says what it waits for and that
-- `cases` doesn't split a list, so the proof splits it with `match`.
import Std (Bool, Nat, List)

def Sorted (xs: List Nat): Prop := match xs with
  | [] => True
  | [_] => True
  | [a, b, ..rest] => a <= b ∧ Sorted [b, ..rest]

theorem sortedHead (xs: List Nat) (sorted: Sorted xs) (n: Nat): n = 4 := cases
