-- expect-error: E-ARITHMETIC
-- A rule with nothing after its name that fitted a place only by computing,
-- with a value the goal doesn't write: the failure after it says what the
-- rule took the place as (SW-7943).
import Std (List)

theorem lost ∀ (x: Nat) (xs: List Nat): [x, ..xs].sum + 1 = xs.sum + x + 2 :=
  rewrite List.sumCons, List.sumCons then arithmetic
