-- SW-3831: a fact with a number too large for the search is left out, not a
-- reason to give up on a goal that doesn't need it.
import Std (Nat, Int)

theorem bound ∀ (n m: Nat) (big: m < Nat.pow 2 2098) (small: n < 5): n < 6 := arithmetic

theorem multiple ∀ (n m: Nat) (big: m ≤ Nat.pow 2 1074 * n) (small: n < 5): n < 6 := arithmetic

theorem apart ∀ (n m: Nat) (big: m ≠ Nat.pow 2 2098) (small: n < 5): n < 6 := arithmetic

theorem onInt ∀ (n m: Int) (big: m < (Nat.pow 2 2098).toInt) (small: n < 5): n < 6 := arithmetic

def fourth (xs: List Nat) (m: Nat) (big: m < Nat.pow 2 2098) (long: 5 < xs.length): Nat := xs.getLt 3
