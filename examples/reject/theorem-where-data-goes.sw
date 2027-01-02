-- expect-error: E-TYPE-MISMATCH
-- A theorem called with its numbers left out: each proof stands where a number
-- goes. What is wrong is said without looking at the proof, whose `cases` has a
-- goal that nothing says there (SW-9471).
import Std (List, Nat)

theorem short ∀ (xs: List Nat) (f: Nat → Nat) (n: Nat)
    (small: ∀ (x: Nat) => f x ≤ x)
    (le: xs.sumBy (x => x) ≤ n):
    xs.sumBy f ≤ n :=
  Nat.leTrans (List.sumByLe xs (x => x) _ (x => cases)) le

-- One left out, and one that is a list.
theorem one ∀ (n m: Nat) (le: n + 1 ≤ m): n ≤ m := Nat.leTrans n (Nat.leSucc n) le

theorem list ∀ (xs ys: List Nat): (xs ++ ys).length = xs.length + ys.length := List.lengthAppend (Nat.leSucc 2) ys

-- With a `_` for each it is right.
theorem right ∀ (xs: List Nat) (f: Nat → Nat) (n: Nat)
    (small: ∀ (x: Nat) => f x ≤ x)
    (le: xs.sumBy (x => x) ≤ n):
    xs.sumBy f ≤ n :=
  Nat.leTrans _ _ _ (List.sumByLe xs (x => x) f small) le
