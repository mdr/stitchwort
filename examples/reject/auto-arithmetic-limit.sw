-- expect-error: E-AUTO-STUCK
-- Three `max`es are three case splits, one inside another: more than `auto`
-- tries, and not more than `arithmetic` written out does. The error says so.
import Std (Nat, auto)

theorem writtenOut ∀ (a b c d e f: Nat): Nat.max a b + Nat.max c d + Nat.max e f ≤ a + b + c + d + e + f := arithmetic

theorem left ∀ (a b c d e f: Nat): Nat.max a b + Nat.max c d + Nat.max e f ≤ a + b + c + d + e + f := auto
