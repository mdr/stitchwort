-- expect-error: E-ARITHMETIC
-- The last arm knows that the month is neither 10 nor 12, which leaves 11.
import Std (Nat)

theorem notEleven ∀ (month: Nat) (low: 9 < month) (high: month < 13): month = 10 ∨ month = 12 := match month with
  | 10 => Inl byComputing
  | 12 => Inr byComputing
  | _ => Inr arithmetic
