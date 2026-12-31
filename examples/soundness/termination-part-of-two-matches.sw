-- expect-error: E-TERMINATION
-- A `Zero` that rebuilds two matched values is related to the parameter of
-- either (SW-9263), but one relation at a time for each argument of a call,
-- and no call is left out. `never 1 0` calls `never 0 1`, whose first argument
-- is smaller, which calls `never 1 0`, whose second one is. Neither goes on
-- getting smaller.
theorem never ∀ (n p: Nat): False := match n, p with
  | Succ Zero, Zero => never Zero (Succ Zero)
  | Zero, Succ Zero => never (Succ Zero) Zero
  | _, _ => never (Succ Zero) Zero

theorem absurd: False := never 1 0
