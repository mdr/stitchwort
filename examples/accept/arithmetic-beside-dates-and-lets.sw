-- What `arithmetic` knows of `Int.toNat`, of a quotient and of a remainder it
-- knows beside a comparison of two dates, and after a `let` of a method of a
-- difference (SW-9428).
import Std (Date, Instant, Int, Nat)

theorem besideDates ∀ (a b c: Int) (h: a ≤ b) (x y: Date) (order: x ≤ y): (a - c).toNat ≤ (b - c).toNat := arithmetic

theorem besideInstants ∀ (a b c: Int) (h: a ≤ b) (x y: Instant) (order: x < y): (a - c).toNat ≤ (b - c).toNat :=
  arithmetic

theorem besideLet ∀ (a b c: Int) (h: a ≤ b): (a - c).toNat ≤ (b - c).toNat :=
  let size := (b - c).toNat
  arithmetic

theorem besideScaledLet ∀ (a b c: Int) (h: a ≤ b): (a - c).toNat ≤ (b - c).toNat :=
  let size := (2 * (b - c) + 1).toNat
  arithmetic

-- This one needs both: what the order of dates says, and what `toNat` is.
theorem ofDates ∀ (x y z: Date) (h: x ≤ y): (x.days - z.days).toNat ≤ (y.days - z.days).toNat := arithmetic

theorem quotient ∀ (m p: Nat) (x y: Date) (order: x ≤ y): m = m / p * p + m % p := arithmetic

theorem quotientLet ∀ (m p: Nat) (a b: Int): m = m / p * p + m % p :=
  let size := (a - b).toNat
  arithmetic

theorem remainder ∀ (x y: Nat) (one two: Date) (order: one ≤ two) (h: y ≠ 0): x % y < y := arithmetic

theorem scaled ∀ (q p: Nat) (x y: Date) (order: x ≤ y): q * (256 * p) = 256 * (q * p) := arithmetic
