-- `arithmetic` after a `rewrite` of a length whose square is in the goal:
-- `xs.length * xs.length` computes partway, to `xs.tail.length +
-- xs.tail.length * xs.length + 1`, so a rewrite that found only the copy
-- left showing gave `arithmetic` atoms no fact mentions (SW-6020).
import Std (Nat, NonEmptyList)

theorem squareBound ∀ (xs: NonEmptyList Nat) (time stripes: Nat)
    (most: time ≤ 21 * (stripes * stripes) + 3 * stripes + 4)
    (grows: stripes ≤ stripes * stripes)
    (same: xs.length = stripes):
    time ≤ 24 * (xs.length * xs.length) + 4 :=
  rewrite same then arithmetic [most, grows]

theorem squareFact ∀ (xs: NonEmptyList Nat) (time n: Nat)
    (most: time ≤ n * n + 1)
    (same: n = xs.length):
    time ≤ xs.length * xs.length + 2 :=
  rewrite <- same then arithmetic
