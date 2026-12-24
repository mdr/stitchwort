-- expect-error: E-ARITHMETIC
-- Seven records give fourteen facts, more than the message lists. It shows
-- the four joined to the goal's values: three that mention one of them, then
-- `x1.b ≤ x1.c`, which reaches the goal only through `x1.a ≤ x1.b`. The ten
-- about `x2` to `x6` are counted, not listed (SW-7902).
import Std (Nat)

type Ordered = { a: Nat, b: Nat, c: Nat, p: a ≤ b, q: b ≤ c }

theorem tooStrong ∀ (x0 x1 x2 x3 x4 x5 x6: Ordered): x0.c ≤ x0.a + x1.a := arithmetic
