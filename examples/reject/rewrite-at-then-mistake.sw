-- A mistake below a `rewrite … at` that is right is told where it is (SW-9354).
-- The `match` and the `rewrite` are tried again with `sum` left as written, where
-- the `rewrite` finds no `both x`: that way never reaches the mistake, and it
-- isn't the one the program is checked by once the mistake is mended.
-- expect-error: E-TYPE-MISMATCH
import Std (Nat)

def both (x: Nat): (Nat, Nat) := (x, x + 1)

def sum (x: Nat): Nat :=
  let (a, b) := both x
  a + b

theorem total ∀ (x n: Nat) (is: sum x = n): n = x + (x + 1) := match pair: both x with
  | (a, b) => rewrite pair at is then (3: Nat)

-- The same of a `rewrite` of the goal.
theorem totalInGoal ∀ (x: Nat): sum x = x + (x + 1) := match pair: both x with | (a, b) => rewrite pair then (3: Nat)

-- A `rewrite` that is itself the mistake is still told.
theorem nothingThere ∀ (x n: Nat) (is: n = 1): n = 1 := match pair: both x with | (a, b) => rewrite pair at is then is
