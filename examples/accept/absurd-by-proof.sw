-- What `()` doesn't find to have no values, proved as the errors of
-- reject/absurd-not-shown-empty.sw say to (SW-9216).
import Std (List, Nat, Void)

theorem ownSuccessor ∀ (n: Nat): n = Succ n → Void
  | h => arithmetic

def anyList (n: Nat): n = Succ n → List Nat
  | h => arithmetic

theorem ownTail ∀ (n: Nat) (xs: List Nat): xs = [n, ..xs] → Void
  | h => arithmetic [Std.Eq.cong .length h]

theorem below ∀ (n: Nat): n < n → Void
  | h => arithmetic
