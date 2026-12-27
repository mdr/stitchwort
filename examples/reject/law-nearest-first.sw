-- expect-error: E-TYPE-MISMATCH
-- Many laws of `Nat` take one number and prove a `≤` or a `<`, and a program that
-- uses more of the library knows more of them. The few that are tried are those
-- whose conclusion is nearest to what is to be proved, not the first by name, so
-- the note names `Nat.zeroLe` (SW-8842).
import Std (Nat)

theorem least ∀ (n: Nat): 0 ≤ n := Nat.leRefl n

theorem written ∀ (n: Nat): 0 ≤ n := Nat.zeroLe n

theorem others ∀ (n: Nat): 0 < Nat.digitCount n ∧ 1 ≤ Nat.factorial n ∧ n ≤ Nat.nextPowerOfTwo n ∧ n ≤ n * n :=
  (Nat.digitCountPos n, Nat.factorialPositive n, Nat.leNextPowerOfTwo n, Nat.leSquare n)
