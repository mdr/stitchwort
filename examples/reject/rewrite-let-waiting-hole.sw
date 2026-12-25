-- expect-error: E-UNSOLVED
-- The `_` in `gives` is made when the rule's `gives (True, k)` says what `e`
-- is. It is a proof about `e`, the lambda's variable, so it isn't a premise
-- of the rule, whose context has `gives` where the lambda's has `e`.

import Std (Nat)

type Box = { n: Nat }

theorem Box.zeroed ∀ (b: Box) (is: b.n = 0): b.n + 1 = 1 := rewrite is

theorem byLet ∀ (k: Box) (zero: k.n = 0) (p: Nat → Prop) (holds: p 1): p (k.n + 1) :=
  let gives := e => e.snd.zeroed _
  rewrite gives (True, k) then holds
