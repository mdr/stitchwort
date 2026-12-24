-- expect-error: E-REWRITE-TARGET
-- `h.right` is a part of a hypothesis, not a name `then` could give a new type.
-- The note is the fix: examples/accept/rewrite-at-part.sw.
import Std (Nat)

theorem swapped ∀ (a b c: Nat) (e: a = b) (h: c = 0 ∧ a = 3): b = 3 ∧ c = 0 :=
  rewrite e at h.right then (h.right, h.left)
