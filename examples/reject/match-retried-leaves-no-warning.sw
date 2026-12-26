-- expect-error: E-TYPE-MISMATCH
-- The arms of the inner `match` fail at first, where a warning says that `f x`
-- isn't in the goal. They check once the arms are given the equation for
-- `f x`, and the warning goes with the attempt it was about: the error left is
-- in another arm (SW-8631).
theorem zeroSum ∀ (a b: Nat) (h: a + b = 0): a = 0 := arithmetic

theorem refined ∀ (f: Nat → Nat) (xs: List Nat) (h: xs.length ≤ xs.length): f 0 ≤ f 0 := match xs with
  | [] => h
  | [x, ..rest] =>
    match f x with
      | 0 =>
        (match zeroSum (f x) 0 arithmetic with
          | _ => arithmetic)
      | _ => arithmetic
