-- expect-error: E-TYPE-MISMATCH
-- A test fact under the head of the goal isn't its reading: `found` is
-- `xs.contains x`, and `x ∈ xs ∧ x < 3` wants `pair found.read k`. The note
-- names the part that differs and says `.read` gives it (SW-3110).
import Std (Bool, List)

theorem pair ∀ [p q: Prop] (a: p) (b: q): p ∧ q := Both a b

theorem goal ∀ (x: Nat) (xs: List Nat) (found: xs.contains x) (k: x < 3): x ∈ xs ∧ x < 3 := pair found k
