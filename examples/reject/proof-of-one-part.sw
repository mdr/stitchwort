-- expect-error: E-TYPE-MISMATCH
-- A definition's name doesn't say that it asks for two proofs. The error
-- says that one is there, and what is left to show.
namespace Example

def Between (low high n: Nat): Prop := low <= n ∧ n <= high

theorem first ∀ (n: Nat) (low: 3 <= n) (high: n <= 9): Between 3 9 n := low

theorem second ∀ (n: Nat) (low: 3 <= n) (high: n <= 9): Between 3 9 n := high

theorem written ∀ (p q: Prop) (known: p): p ∧ q := known

theorem both ∀ (n: Nat) (low: 3 <= n) (high: n <= 9): Between 3 9 n := (low, high)
