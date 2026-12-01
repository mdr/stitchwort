-- arithmetic splits a membership in a literal list into one case per
-- element; the empty tail (`Void`) closes its case, whatever the length.
import Std (List, Nat)

theorem one ∀ (n: Nat) (h: n ∈ [7]): n = 7 := arithmetic
theorem three ∀ (n: Nat) (h: n ∈ [1, 2, 3]): n < 5 := arithmetic
theorem five ∀ (n: Nat) (h: n ∈ [2, 4, 6, 8, 10]): 2 ≤ n ∧ n ≤ 10 := arithmetic
theorem bounded: ∀ (n ∈ [1, 2, 3]) => n < 5 := n h => arithmetic
theorem empty ∀ (n: Nat) (h: n ∈ []): n = 99 := arithmetic

-- A chain of cases each closed at once costs no split, so a long list
-- stays within arithmetic's limit on splits.
theorem twelve ∀ (n: Nat) (h: n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]): n ≤ 12 := arithmetic

-- Two memberships together.
theorem sum ∀ (n m: Nat) (h: n ∈ [1, 2, 3]) (k: m ∈ [4, 5]): n + m ≤ 8 := arithmetic

-- Literal lists joined by `++` split the same way.
theorem appended ∀ (n: Nat) (h: n ∈ [1, 2] ++ [5, 6]): n < 7 := arithmetic
