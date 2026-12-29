-- SW-8460: a lemma used through a `let`'s lambda, with the lemma's premise
-- left off: `gives (True, k)` then still waits for `k.n = 0`, which `rewrite`
-- proves as a premise of the rule. Written `e.snd.zeroed _`, the `_` is part
-- of the lambda and no premise (`reject/rewrite-let-waiting-hole.sw`).

import Std (Nat)

type Box = { n: Nat }

theorem Box.zeroed ∀ (b: Box) (is: b.n = 0): b.n + 1 = 1 := rewrite is

theorem byLet ∀ (k: Box) (zero: k.n = 0) (p: Nat → Prop) (holds: p 1): p (k.n + 1) :=
  let gives := e => e.snd.zeroed
  rewrite gives (True, k) then holds
