-- `rewrite` finds a call that `<`, `≤` or `*` looked inside: `xs.length`
-- computes to `Succ xs.tail.length`, so `i < xs.length` computes to
-- `i ≤ xs.tail.length`, with no `xs.length` left in it, yet the goal as
-- written keeps it (SW-6020).
import Std (List, Nat, NonEmptyList)

theorem belowLength ∀ (xs: NonEmptyList Nat) (n i: Nat) (same: xs.length = n) (below: i < n): i < xs.length :=
  rewrite same then below

theorem belowRangeLength ∀ (xs: NonEmptyList Nat) (n i: Nat)
    (same: (0 ..< xs.length).length = n)
    (below: i < n):
    i < (0 ..< xs.length).length :=
  rewrite same then below

-- Both copies in `xs.length * xs.length`, where the product computes to
-- `xs.tail.length + xs.tail.length * xs.length + 1`, which shows only one.
theorem squareOfLength ∀ (xs: NonEmptyList Nat) (ys: List Nat) (t: Nat)
    (most: t ≤ ys.length * ys.length)
    (same: xs.length = ys.length):
    t ≤ xs.length * xs.length :=
  rewrite same then most
