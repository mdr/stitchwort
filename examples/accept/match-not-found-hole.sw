-- expect-warning: W-MATCH-NOT-FOUND
-- A named `match` that finds nothing in the goal, with an argument of an arm
-- left to be worked out: the unknown could have used the equation, and what
-- it came to doesn't, so this warns as `h n` would (SW-8742).
import Std (Nat)

theorem hole ∀ (p: Nat → Prop) (h: ∀ (k: Nat) => p k) (n: Nat): p n := match e: n + n with
  | 0 => h _
  | Succ m => h _
