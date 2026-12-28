-- expect-error: E-REWRITE-NOTHING

import Std (Nat)

-- `rewrite` compares what terms compute to: `n / 1` computes to
-- `Nat.divFuel n n 1` and `Succ n / 1` to `Succ (Nat.divFuel n n 1)`. The goal
-- has the first only inside the second, so the first rule opens that, and the
-- second finds nothing left to replace.
-- The message shows what it looked for and that the goal already holds.
theorem bad ∀ (n: Nat): Succ n / 1 = Succ n := rewrite Nat.divOne n, Nat.divOne (Succ n)
