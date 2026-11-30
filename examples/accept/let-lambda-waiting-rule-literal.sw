-- A `rewrite` rule's own number literal whose type only a `let`'s waiting
-- `e.snd` says: `get x` resumes that `e.snd` as soon as it is applied
-- (D3819), so the rule's `1` is an `Int`, as `x.snd` is, before the rule's
-- own checks are defaulted. Defaulted first, it would be a `Nat`, and the
-- `let` would fail.

import Std (List)

theorem wrappedLength ∀ (x: (Nat, Int))
    (wrap: ∀ [a: Type] (n: a) => [n].length = 1)
    (p: Nat → Prop) (h: p 1):
    p [x.snd + 1].length :=
  let get := e => e.snd
  rewrite wrap (get x + 1) then h
