-- `arithmetic` and a remainder by an unknown. On `Nat`, `x % p` is the
-- subtraction `x - x / p * p`, and it knows that `x / p * p` is at most `x`,
-- so that the subtraction doesn't stop at 0.
import Std (Nat)

theorem quotientAndRest ∀ (a p: Nat): a = a / p * p + a % p := arithmetic

theorem dividedAtMost ∀ (a p: Nat): a / p * p ≤ a := arithmetic

theorem eitherOrder ∀ (a p: Nat): p * (a / p) + a % p = a := arithmetic

theorem nothingLeft ∀ (a p: Nat) (even: a % p = 0): a / p * p = a := arithmetic

theorem fromAFact ∀ (a p rest: Nat) (left: a % p = rest): a = a / p * p + rest := arithmetic

theorem numberAdded ∀ (a p: Nat): a + 1 = (a + 1) / p * p + (a + 1) % p := arithmetic

theorem twoDivisors ∀ (a p q: Nat): a + a = a / p * p + a % p + (a / q * q + a % q) := arithmetic

-- A number divided first, as the bytes of a number are read.
theorem byteFirst ∀ (n p: Nat): n = (n / 256 / p * p + n / 256 % p) * 256 + n % 256 := arithmetic
